#!/usr/bin/env python3
"""Obj interpreter v1.0

  python interpreter.py FILE.in [args...]   run a file
  python interpreter.py -c "CODE"           run a line of code
  python interpreter.py                     interactive prompt
  python interpreter.py --version | --help
"""
import importlib
import json
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import time

VERSION = "1.0"



class ObjError(Exception): pass
class Break(Exception): pass
class Continue(Exception): pass
class Halt(Exception):
    def __init__(self, code=0): self.code = code
class Return(Exception):
    def __init__(self, value): self.value = value


# ---------------- Lexer ----------------
TOKEN = re.compile(r'''(?P<SKIP>[ \t\r]+|\#[^\n]*)|(?P<NL>\n)
 |(?P<NUM>\d+(?:\.\d+)?)|(?P<STR>"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*')
 |(?P<ID>[A-Za-z_]\w*)
 |(?P<OP>\+\+|--|\*\*|==|!=|<=|>=|\+=|-=|\*=|/=|[-+*/%=<>&.,:;(){}\[\]])
 |(?P<BAD>.)''', re.X)
ESCAPES = {"n": "\n", "t": "\t", "\\": "\\", '"': '"', "'": "'"}

def lex(src):
    out, line, stack = [], 1, []
    for m in TOKEN.finditer(src):
        kind, text = m.lastgroup, m.group()
        if kind == "NL":
            if not stack or stack[-1] == "{":   # newlines don't end statements inside ( [
                out.append(("NL", "\n", line))
            line += 1
            continue
        if kind == "SKIP": continue
        if kind == "BAD": raise ObjError(f"line {line}: unexpected character {text!r}")
        if kind == "STR":
            text = re.sub(r"\\(.)", lambda e: ESCAPES.get(e[1], e[0]), text[1:-1])
        if kind == "OP":
            if text in ("(", "[", "{"): stack.append(text)
            elif text in (")", "]", "}") and stack: stack.pop()
        out.append((kind, text, line))
    return out + [("EOF", "", line)]


# ---------------- Parser ----------------
BINARY = [["or"], ["and"], ["not"], ["==", "!=", "<", ">", "<=", ">="],
          ["+", "-"], ["*", "/", "%"]]

class Parser:
    def __init__(self, src): self.t, self.i = lex(src), 0

    def peek(self, n=0): return self.t[min(self.i + n, len(self.t) - 1)]
    def next(self):
        tok = self.peek(); self.i += 1; return tok
    def at(self, text): return self.peek()[0] in ("OP", "ID", "NL") and self.peek()[1] == text
    def eat(self, text):
        if self.at(text): self.i += 1; return True
        return False
    def error(self, msg):
        raise ObjError(f"line {self.peek()[2]}: {msg}, got {self.peek()[1]!r}")
    def expect(self, text):
        if not self.eat(text): self.error(f"expected {text!r}")
    def name(self):
        if self.peek()[0] != "ID": self.error("expected a name")
        return self.next()[1]
    def skip(self):
        while self.eat("\n") or self.eat(";"): pass
    def follows(self, word):          # else / except / callback may start on a new line
        save = self.i
        self.skip()
        if self.eat(word): return True
        self.i = save
        return False

    def program(self):
        body = []
        self.skip()
        while self.peek()[0] != "EOF":
            body.append(self.statement()); self.skip()
        return body

    def block(self):
        self.skip(); self.expect("{"); body = []; self.skip()
        while not self.eat("}"):
            body.append(self.statement()); self.skip()
        return body

    def type(self):
        base, args = self.name(), []
        if self.eat("["):
            while True:
                args.append(int(float(self.next()[1])) if self.peek()[0] == "NUM" else self.type())
                if not self.eat(","): break
            self.expect("]")
        return (base, tuple(args))

    def condition(self):
        self.expect("("); e = self.expr(); self.expect(")"); return e

    def statement(self):
        line = self.peek()[2]
        if self.eat("obj"):
            t = self.type(); n = self.name()
            return ("declare", line, t, n, self.expr() if self.eat("=") else None)
        if self.eat("export"):
            return ("export", line, self.statement())
        if self.eat("func"): return self.func(line)
        if self.eat("class"):
            n = self.name(); return ("class", line, n, self.block())
        if self.eat("if"):
            c, body = self.condition(), self.block()
            other = []
            if self.follows("else"):
                other = [self.statement()] if self.at("if") else self.block()
            return ("if", line, c, body, other)
        if self.eat("while"):
            return ("while", line, self.condition(), self.block())
        if self.eat("for"):
            self.expect("(")
            if self.peek(1)[1] == "in":
                n = self.name(); self.next(); seq = self.expr(); self.expect(")")
                return ("foreach", line, n, seq, self.block())
            init = self.statement(); self.expect(";")
            c = self.expr(); self.expect(";")
            step = self.statement(); self.expect(")")
            return ("for", line, init, c, step, self.block())
        if self.eat("try"):
            body, var, handler, last = self.block(), None, None, None
            if self.follows("except"):
                self.expect("("); var = self.name(); self.expect(")"); handler = self.block()
            if self.follows("callback"): last = self.block()
            return ("try", line, body, var, handler, last)
        if self.eat("then"):
            n, c, body = self.name(), self.condition(), self.block()
            return ("then", line, n, c, body, self.block() if self.follows("else") else [])
        if self.eat("return"):
            kind, text = self.peek()[:2]
            done = kind in ("NL", "EOF") or (kind == "OP" and text in (";", "}"))
            return ("return", line, None if done else self.expr())
        if self.eat("break"): return ("break", line)
        if self.eat("continue"): return ("continue", line)
        if self.at("import"): return ("expr", line, self.expr())
        target = self.expr()
        for op in ("=", "+=", "-=", "*=", "/="):
            if self.eat(op):
                if target[0] not in ("var", "index", "field", "deref"): self.error("cannot assign to this")
                return ("assign", line, target, op[:-1], self.expr())
        return ("expr", line, target)

    def func(self, line):
        rtype = self.type(); name = self.name(); self.expect("(")
        params = []
        while not self.eat(")"):
            params.append((self.type(), self.name())); self.eat(",")
        return ("func", line, rtype, name, params, self.block())

    def expr(self, level=0):
        if level == len(BINARY): return self.unary()
        line = self.peek()[2]
        if BINARY[level] == ["not"]:
            if self.eat("not"): return ("not", line, self.expr(level))
            return self.expr(level + 1)
        left = self.expr(level + 1)
        while any(self.at(op) for op in BINARY[level]):
            op = self.next()[1]
            left = ("binary", line, op, left, self.expr(level + 1))
        return left

    def unary(self):
        line = self.peek()[2]
        if self.eat("-"): return ("neg", line, self.unary())
        if self.eat("*"): return ("deref", line, self.unary())
        if self.eat("&"): return ("address", line, self.unary())
        base = self.postfix()
        if self.eat("**"): return ("binary", line, "**", base, self.unary())
        return base

    def items(self, close, item):
        out = []
        self.skip()
        while not self.eat(close):
            out.append(item()); self.skip(); self.eat(","); self.skip()
        return out

    def postfix(self):
        e = self.primary()
        while True:
            line = self.peek()[2]
            if self.eat("("): e = ("call", line, e, self.items(")", self.expr))
            elif self.eat("["):
                e = ("index", line, e, self.expr()); self.expect("]")
            elif self.eat("."): e = ("field", line, e, self.name())
            elif self.at("++") or self.at("--"):
                e = ("incr", line, e, 1 if self.next()[1] == "++" else -1)
            else: return e

    def pair(self):
        key = self.expr(); self.expect(":"); return (key, self.expr())

    def primary(self):
        kind, text, line = self.next()
        if kind == "NUM": return ("lit", line, float(text) if "." in text else int(text))
        if kind == "STR": return ("lit", line, text)
        if text == "(":
            e = self.expr(); self.expect(")"); return e
        if text == "[": return ("list", line, self.items("]", self.expr))
        if text == "{":
            self.skip()
            record = self.peek()[0] == "ID" and self.peek(1)[1] == ":"
            return ("record" if record else "dict", line, self.items("}", self.pair))
        if kind == "ID":
            if text in ("True", "False"): return ("lit", line, text == "True")
            if text == "Null": return ("lit", line, None)
            if text == "new":
                n = self.name(); self.expect("(")
                return ("new", line, n, self.items(")", self.expr))
            if text == "import":
                path = [self.name()]
                while self.eat("."): path.append(self.name())
                alias = self.name() if self.eat("as") else None
                return ("import", line, path, alias)
            return ("var", line, text)
        self.i -= 1
        self.error("expected an expression")


# ---------------- Runtime values ----------------
class TList(list): elem = None
class TDict(dict): types = None
class Record:
    def __init__(self, fields): self.fields = fields
class Module(Record): pass
class Memory(list):
    def __init__(self, n): super().__init__([None] * n)
class Instance:
    def __init__(self, cls): self.cls, self.fields = cls, {}
class Class:
    def __init__(self, name, body, env): self.name, self.body, self.env = name, body, env
class Func:
    def __init__(self, node, env, this=None): self.node, self.env, self.this = node, env, this
class Pointer:
    def __init__(self, get, set): self.get, self.set = get, set

def fmt(v, nested=False):
    if v is None: return "Null"
    if isinstance(v, str): return repr(v) if nested else v
    if isinstance(v, list): return "[" + ", ".join(fmt(x, True) for x in v) + "]"
    if isinstance(v, dict): return "{" + ", ".join(f"{fmt(k, True)}: {fmt(x, True)}" for k, x in v.items()) + "}"
    if isinstance(v, Record): return "{" + ", ".join(f"{k}: {fmt(x, True)}" for k, x in v.fields.items()) + "}"
    if isinstance(v, Instance): return f"<{v.cls.name}>"
    if isinstance(v, Pointer): return "<ptr>"
    return str(v)

def check(t, v):
    """Return v if it fits type t, otherwise raise."""
    base, args = t
    bad = ObjError(f"type error: {fmt(v, True)} is not {base}")
    if base == "any": return v
    if base == "option": return None if v is None else check(args[0], v)
    if base == "null":
        if v is None: return v
        raise bad
    number = isinstance(v, (int, float)) and not isinstance(v, bool)
    if base == "integer": ok = number and isinstance(v, int)
    elif base == "float":
        if number: return float(v)
        ok = False
    elif base == "numeric": ok = number
    elif base == "str": ok = isinstance(v, str)
    elif base == "char": ok = isinstance(v, str) and len(v) == 1
    elif base == "bool": ok = isinstance(v, bool)
    elif base == "list":
        if isinstance(v, TList) and args[0][0] == "any": return v
        ok = isinstance(v, TList) and v.elem in (None, args[0])
        if ok:
            v[:] = [check(args[0], x) for x in v]; v.elem = args[0]
    elif base == "dict":
        ok = isinstance(v, TDict) and v.types in (None, args)
        if ok:
            for k in list(v):
                check(args[0], k); v[k] = check(args[1], v[k])
            v.types = args
    elif base == "ptr":
        ok = isinstance(v, Pointer)
        if ok: check(args[0], v.get())
    elif base == "data": ok = isinstance(v, Record)
    elif base == "mod": ok = isinstance(v, Module)
    elif base == "mem": ok = isinstance(v, Memory)
    else: ok = isinstance(v, Instance) and v.cls.name == base
    if not ok: raise bad
    return v


class Var:
    def __init__(self, value, type=("any", ())):
        self.type, self.value, self.watchers = type, check(type, value), []
    def get(self): return self.value
    def set(self, value):
        self.value = check(self.type, value)
        for w in list(self.watchers): w.fire()

class Env:
    def __init__(self, parent=None): self.vars, self.parent = {}, parent
    def find(self, name):
        env = self
        while env:
            if name in env.vars: return env.vars[name]
            env = env.parent
        raise ObjError(f"undefined name {name!r}")

class Watcher:
    def __init__(self, interp, env, cond, yes, no):
        self.interp, self.env, self.cond, self.yes, self.no = interp, env, cond, yes, no
        self.vars, self.busy = [], False
    def fire(self):
        if self.busy: return           # a watcher cannot retrigger itself
        self.busy = True
        try:
            self.interp.block(self.yes if self.interp.truth(self.cond, self.env) else self.no, self.env)
        finally: self.busy = False
    def stop(self):
        for v in self.vars:
            if self in v.watchers: v.watchers.remove(self)

def names_in(node):
    if isinstance(node, tuple) and node and node[0] == "var": yield node[2]
    elif isinstance(node, (tuple, list)):
        for child in node: yield from names_in(child)


# ---------------- Standard library ----------------
def need(value, kind, what):
    """Raise a readable error unless value has the Python type `kind`."""
    ok = isinstance(value, kind)
    if ok and isinstance(value, bool) and kind is not bool:
        ok = False
    if not ok:
        names = {str: "a str", int: "an integer", list: "a list",
                 dict: "a dict", bool: "a bool"}
        raise TypeError(f"{what} must be {names.get(kind, 'a number')}")
    return value


# ---------------- str methods ----------------
def str_upper(rt, s):
    return s.upper()


def str_lower(rt, s):
    return s.lower()


def str_trim(rt, s):
    return s.strip()


def str_split(rt, s, sep=None):
    if sep == "":
        return rt.new_list(list(s), "str")
    return rt.new_list(s.split(sep), "str")


def str_replace(rt, s, old, new):
    need(old, str, "old")
    need(new, str, "new")
    return s.replace(old, new)


def str_contains(rt, s, part):
    return need(part, str, "part") in s


def str_starts(rt, s, part):
    return s.startswith(need(part, str, "part"))


def str_ends(rt, s, part):
    return s.endswith(need(part, str, "part"))


def str_find(rt, s, part):
    return s.find(need(part, str, "part"))


def str_slice(rt, s, start, end=None):
    need(start, int, "start")
    return s[start:end]


def str_repeat(rt, s, times):
    return s * need(times, int, "times")


def str_is_digit(rt, s):
    return s.isdigit()


def str_is_alpha(rt, s):
    return s.isalpha()


def str_is_space(rt, s):
    return s.isspace()


def str_code(rt, s):
    if len(s) != 1:
        raise ValueError("code() needs a single char")
    return ord(s)


STR_METHODS = {
    "upper": str_upper,
    "lower": str_lower,
    "trim": str_trim,
    "split": str_split,
    "replace": str_replace,
    "contains": str_contains,
    "starts_with": str_starts,
    "ends_with": str_ends,
    "find": str_find,
    "slice": str_slice,
    "repeat": str_repeat,
    "is_digit": str_is_digit,
    "is_alpha": str_is_alpha,
    "is_space": str_is_space,
    "code": str_code,
}


# ---------------- list methods ----------------
def list_push(rt, xs, value):
    xs.append(rt.fit_item(xs, value))


def list_pop(rt, xs):
    if not xs:
        raise IndexError("pop from an empty list")
    return xs.pop()


def list_insert(rt, xs, index, value):
    need(index, int, "index")
    xs.insert(index, rt.fit_item(xs, value))


def list_remove_at(rt, xs, index):
    need(index, int, "index")
    if not 0 <= index < len(xs):
        raise IndexError(f"index {index} out of range")
    return xs.pop(index)


def list_contains(rt, xs, value):
    return value in xs


def list_index_of(rt, xs, value):
    return xs.index(value) if value in xs else -1


def list_reverse(rt, xs):
    xs.reverse()


def list_sort(rt, xs):
    xs.sort()


def list_sort_by(rt, xs, key):
    xs.sort(key=lambda item: rt.invoke(key, [item]))


def list_slice(rt, xs, start, end=None):
    need(start, int, "start")
    return rt.new_list(xs[start:end])


def list_join(rt, xs, sep=""):
    need(sep, str, "separator")
    return sep.join(rt.show(x) for x in xs)


def list_map(rt, xs, fn):
    return rt.new_list([rt.invoke(fn, [x]) for x in xs])


def list_filter(rt, xs, fn):
    kept = []
    for item in xs:
        answer = rt.invoke(fn, [item])
        if need(answer, bool, "filter result"):
            kept.append(item)
    return rt.new_list(kept)


def list_reduce(rt, xs, fn, start):
    total = start
    for item in xs:
        total = rt.invoke(fn, [total, item])
    return total


def list_sum(rt, xs):
    return sum(xs)


def list_min(rt, xs):
    return min(xs)


def list_max(rt, xs):
    return max(xs)


def list_clear(rt, xs):
    xs.clear()


def list_copy(rt, xs):
    return rt.new_list(list(xs))


LIST_METHODS = {
    "push": list_push,
    "pop": list_pop,
    "insert": list_insert,
    "remove_at": list_remove_at,
    "contains": list_contains,
    "index_of": list_index_of,
    "reverse": list_reverse,
    "sort": list_sort,
    "sort_by": list_sort_by,
    "slice": list_slice,
    "join": list_join,
    "map": list_map,
    "filter": list_filter,
    "reduce": list_reduce,
    "sum": list_sum,
    "min": list_min,
    "max": list_max,
    "clear": list_clear,
    "copy": list_copy,
}


# ---------------- dict methods ----------------
def dict_keys(rt, d):
    return rt.new_list(list(d.keys()))


def dict_values(rt, d):
    return rt.new_list(list(d.values()))


def dict_has(rt, d, key):
    return key in d


def dict_get(rt, d, key, default=None):
    return d.get(key, default)


def dict_remove(rt, d, key):
    if key not in d:
        raise KeyError(key)
    return d.pop(key)


def dict_clear(rt, d):
    d.clear()


DICT_METHODS = {
    "keys": dict_keys,
    "values": dict_values,
    "has": dict_has,
    "get": dict_get,
    "remove": dict_remove,
    "clear": dict_clear,
}


def method_for(value, name):
    """Find a built-in method for a str, list or dict value."""
    for kind, table in ((str, STR_METHODS), (list, LIST_METHODS),
                        (dict, DICT_METHODS)):
        if isinstance(value, kind):
            return table.get(name)
    return None


# ---------------- built-in modules ----------------
def math_module(rt):
    names = ("sqrt", "pi", "e", "floor", "ceil", "sin", "cos", "tan",
             "log", "log10", "exp", "gcd")
    members = {name: getattr(math, name) for name in names}
    members["abs"] = abs
    members["round"] = round
    members["min"] = min
    members["max"] = max
    return members


def random_module(rt):
    generator = random.Random()

    def integer(low, high):
        return generator.randint(low, high)

    def choice(xs):
        return generator.choice(xs)

    def shuffle(xs):
        generator.shuffle(xs)

    return {
        "seed": generator.seed,
        "integer": integer,
        "float": generator.random,
        "choice": choice,
        "shuffle": shuffle,
    }


def time_module(rt):
    return {
        "now": time.time,
        "clock": time.perf_counter,
        "sleep": time.sleep,
        "date": lambda: time.strftime("%Y-%m-%d"),
    }


def files_module(rt):
    def path_of(name):
        return os.path.join(rt.folder, need(name, str, "path"))

    def read(name):
        with open(path_of(name), encoding="utf-8") as handle:
            return handle.read()

    def write(name, text):
        with open(path_of(name), "w", encoding="utf-8") as handle:
            handle.write(need(text, str, "text"))

    def append(name, text):
        with open(path_of(name), "a", encoding="utf-8") as handle:
            handle.write(need(text, str, "text"))

    def exists(name):
        return os.path.exists(path_of(name))

    def lines(name):
        return rt.new_list(read(name).splitlines(), "str")

    def read_bytes(name):
        with open(path_of(name), "rb") as handle:
            return rt.new_list(list(handle.read()), "integer")

    def write_bytes(name, data):
        with open(path_of(name), "wb") as handle:
            handle.write(bytes(data))

    return {"read": read, "write": write, "append": append,
            "exists": exists, "lines": lines,
            "read_bytes": read_bytes, "write_bytes": write_bytes}


def json_module(rt):
    def encode(value):
        return json.dumps(rt.to_plain(value))

    def decode(text):
        return rt.from_plain(json.loads(need(text, str, "text")))

    return {"encode": encode, "decode": decode}


MODULES = {
    "math": math_module,
    "random": random_module,
    "time": time_module,
    "files": files_module,
    "json": json_module,
}

# ---------------- system modules ----------------
def resolve(rt, name):
    """Relative paths start at the folder of the running script."""
    return os.path.join(rt.folder, need(name, str, "path"))


def os_module(rt):
    def run(command):
        """Run a program. command is a list such as ["gcc", "a.c"]."""
        need(command, list, "command")
        sys.stdout.flush()
        done = subprocess.run([str(x) for x in command], cwd=rt.folder or None,
                              capture_output=True, text=True)
        return Record({"code": done.returncode, "out": done.stdout, "err": done.stderr})

    def stop(code=0):
        raise Halt(need(code, int, "exit code"))

    return {
        "name": platform.system().lower(),
        "cwd": os.getcwd,
        "script_dir": lambda: os.path.abspath(rt.folder),
        "env": lambda key, default=None: os.environ.get(key, default),
        "list": lambda name=".": rt.new_list(sorted(os.listdir(resolve(rt, name))), "str"),
        "mkdir": lambda name: os.makedirs(resolve(rt, name), exist_ok=True),
        "rmdir": lambda name: os.rmdir(resolve(rt, name)),
        "remove": lambda name: os.remove(resolve(rt, name)),
        "rename": lambda old, new: os.replace(resolve(rt, old), resolve(rt, new)),
        "copy": lambda old, new: shutil.copy(resolve(rt, old), resolve(rt, new)) and None,
        "run": run,
        "exit": stop,
    }


def path_module(rt):
    return {
        "join": lambda *parts: os.path.join(*parts),
        "name": os.path.basename,
        "parent": os.path.dirname,
        "extension": lambda p: os.path.splitext(p)[1],
        "stem": lambda p: os.path.splitext(os.path.basename(p))[0],
        "absolute": lambda p: os.path.abspath(resolve(rt, p)),
        "exists": lambda p: os.path.exists(resolve(rt, p)),
        "is_file": lambda p: os.path.isfile(resolve(rt, p)),
        "is_dir": lambda p: os.path.isdir(resolve(rt, p)),
    }


def cli_module(rt):
    def has_flag(name):
        return name in rt.args

    def option(name, default=None):
        """cli.option("-o", "out.exe") reads:  -o value"""
        if name in rt.args:
            at = rt.args.index(name)
            if at + 1 < len(rt.args):
                return rt.args[at + 1]
        return default

    return {"args": rt.args, "has": has_flag, "option": option}


MODULES.update({"os": os_module, "path": path_module, "cli": cli_module})


# ---------------- bridge to Python libraries (import py.name) ----------------
class Foreign:
    """A Python module, class, function or object."""
    def __init__(self, rt, target):
        self.rt, self.target = rt, target

    def __call__(self, *args):
        return wrap(self.rt, self.target(*[unwrap(self.rt, x) for x in args]))


def wrap(rt, value):
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    if isinstance(value, (list, tuple)):
        return TList(wrap(rt, x) for x in value)
    if isinstance(value, dict):
        return TDict((k, wrap(rt, v)) for k, v in value.items())
    return Foreign(rt, value)


def unwrap(rt, value):
    if isinstance(value, Foreign):
        return value.target
    if isinstance(value, list):
        return [unwrap(rt, x) for x in value]
    if isinstance(value, dict):
        return {k: unwrap(rt, v) for k, v in value.items()}
    if isinstance(value, Func):
        return lambda *a: unwrap(rt, rt.call(value, [wrap(rt, x) for x in a]))
    return value


# ---------------- Interpreter ----------------
STATEMENTS = {"declare", "assign", "expr", "if", "while", "for", "foreach",
              "try", "then", "return", "break", "continue"}

def type_name(v):
    for kind, name in ((bool, "bool"), (int, "integer"), (float, "float"), (str, "str"),
                       (list, "list"), (dict, "dict"), (Module, "mod"), (Record, "data")):
        if isinstance(v, kind): return name
    if v is None: return "null"
    if isinstance(v, Instance): return v.cls.name
    return "ptr" if isinstance(v, Pointer) else "func"

def divide(a, b):                      # integer / integer truncates toward zero
    if isinstance(a, int) and isinstance(b, int):
        q = abs(a) // abs(b)
        return q if (a < 0) == (b < 0) else -q
    return a / b

OPS = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
       "/": divide, "%": lambda a, b: a - b * divide(a, b) if isinstance(a, int) and isinstance(b, int) else math.fmod(a, b),
       "**": lambda a, b: a ** b, "==": lambda a, b: a == b, "!=": lambda a, b: a != b,
       "<": lambda a, b: a < b, ">": lambda a, b: a > b,
       "<=": lambda a, b: a <= b, ">=": lambda a, b: a >= b}

def printf(f, *args):
    values = iter(args)
    kinds = {"i": "integer", "f": "float", "s": "str", "b": "bool"}
    def sub(m):
        if m[1] == "%": return "%"
        v = next(values, None)
        v = check((kinds[m[1]], ()), v)
        return f"{v:f}" if m[1] == "f" else fmt(v)
    print(re.sub(r"%([ifsb%])", sub, f))

def halt(): raise Halt()

class Interpreter:
    def __init__(self, folder=".", args=()):
        self.folder, self.cache, self.exports = folder, {}, {}
        self.args = TList(args)
        self.hook = None               # called before each statement when tracing
        self.globals = Env()
        console = Module({
            "print": lambda *a: print(*map(fmt, a)),
            "printf": printf,
            "error": lambda *a: print(*map(fmt, a), file=sys.stderr),
            "input": lambda p="": input(p)})
        def read(path):
            with open(os.path.join(self.folder, path), encoding="utf-8") as f: return f.read()
        argv = self.args
        builtins = {"console": console, "halt": halt, "integer": int, "float": float,
                    "str": fmt, "bool": bool, "len": len, "has": lambda d, k: k in d,
                    "read": read, "args": argv, "error": self.throw,
                    "range": lambda *a: self.new_list(range(*a), "integer"),
                    "typeof": type_name, "chr": chr, "ord": ord}
        for k, v in builtins.items(): self.globals.vars[k] = Var(v)

    def throw(self, msg): raise ObjError(msg)

    # services used by the standard library
    def show(self, value): return fmt(value)
    def new_list(self, items, elem=None):
        out = TList(items)
        if elem: out.elem = (elem, ())
        return out
    def fit_item(self, xs, value):
        elem = getattr(xs, "elem", None)
        return check(elem, value) if elem else value
    def invoke(self, fn, values):
        if isinstance(fn, Func): return self.call(fn, values)
        if not callable(fn): raise ObjError("this is not a function")
        return fn(*values)
    def to_plain(self, v):
        if isinstance(v, list): return [self.to_plain(x) for x in v]
        if isinstance(v, dict): return {k: self.to_plain(x) for k, x in v.items()}
        if isinstance(v, Record): return {k: self.to_plain(x) for k, x in v.fields.items()}
        return v
    def from_plain(self, v):
        if isinstance(v, list): return TList(self.from_plain(x) for x in v)
        if isinstance(v, dict): return TDict((k, self.from_plain(x)) for k, x in v.items())
        return v

    def run_program(self, source, env=None):
        env = env or Env(self.globals)
        count = 0
        for stmt in Parser(source).program():
            try:
                self.eval(stmt, env)
            except ObjError as e:
                count += 1
                print(f"error: {e}", file=sys.stderr)
            except (Break, Continue, Return):
                count += 1
                print(f"error: line {stmt[1]}: break/continue/return used outside its place", file=sys.stderr)
        if count:
            raise ObjError(f"{count} error(s) found")

    def eval(self, node, env):
        if self.hook and node[0] in STATEMENTS: self.hook(node)
        try:
            return getattr(self, "do_" + node[0])(env, *node[2:])
        except (Break, Continue, Return, Halt): raise
        except RecursionError: raise
        except ObjError as e:
            if str(e).startswith("line "): raise
            raise ObjError(f"line {node[1]}: {e}") from None
        except Exception as e:
            raise ObjError(f"line {node[1]}: {type(e).__name__}: {e}") from None

    def block(self, body, env):
        inner = Env(env)
        for stmt in body: self.eval(stmt, inner)

    def truth(self, node, env):
        v = self.eval(node, env)
        if not isinstance(v, bool): raise ObjError("condition must be a bool")
        return v

    # places: anything that can be read, written or pointed at
    def place(self, node, env):
        kind = node[0]
        if kind == "var":
            v = env.find(node[2]); return Pointer(v.get, v.set)
        if kind == "deref":
            p = self.eval(node[2], env)
            if not isinstance(p, Pointer): raise ObjError("can only dereference a pointer")
            return p
        obj = self.eval(node[2], env)
        if kind == "field":
            key = node[3]
            if isinstance(obj, Instance):
                v = obj.fields.get(key)
                if v is None: raise ObjError(f"no field {key!r}")
                return Pointer(v.get, v.set)
            if type(obj) is not Record: raise ObjError(f"cannot write field {key!r}")
            obj = obj.fields
        elif kind == "index":
            key = self.eval(node[3], env)
            if isinstance(obj, list):
                if not 0 <= key < len(obj): raise ObjError(f"index {key} out of range")
                if isinstance(obj, Memory) and key == 0: raise ObjError("mem[0] is the null address")
        else: raise ObjError("this has no address")
        def write(v):
            if isinstance(obj, TList) and obj.elem: v = check(obj.elem, v)
            if isinstance(obj, TDict) and obj.types:
                check(obj.types[0], key); v = check(obj.types[1], v)
            obj[key] = v
        return Pointer(lambda: obj[key], write)

    # statements
    def do_declare(self, env, t, name, expr):
        if t[0] == "mem" and expr is None: value = Memory(t[1][0])
        elif expr is None:
            if t[0] not in ("option", "null"): raise ObjError(f"{name!r} needs a value")
            value = None
        else: value = self.eval(expr, env)
        env.vars[name] = Var(value, t)
    def do_assign(self, env, target, op, expr):
        place = self.place(target, env)
        value = self.eval(expr, env)
        place.set(OPS[op](place.get(), value) if op else value)
    def do_expr(self, env, e):
        value = self.eval(e, env)
        if e[0] == "import": env.vars[e[3] or e[2][-1]] = Var(value)
    def do_export(self, env, stmt):
        self.eval(stmt, env)
        name = stmt[3] if stmt[0] in ("func", "declare") else stmt[2]
        self.exports[name] = env.find(name).value
    def do_func(self, env, rtype, name, params, body):
        env.vars[name] = Var(Func((rtype, name, params, body), env))
    def do_class(self, env, name, body):
        env.vars[name] = Var(Class(name, body, env))
    def do_if(self, env, c, body, other):
        self.block(body if self.truth(c, env) else other, env)
    def loop_body(self, body, env):
        try: self.block(body, env)
        except Continue: pass
        except Break: return False
        return True
    def do_while(self, env, c, body):
        while self.truth(c, env):
            if not self.loop_body(body, env): break
    def do_for(self, env, init, c, step, body):
        env = Env(env); self.eval(init, env)
        while self.truth(c, env):
            if not self.loop_body(body, env): break
            self.eval(step, env)
    def do_foreach(self, env, name, seq, body):
        for item in list(self.eval(seq, env)):
            inner = Env(env); inner.vars[name] = Var(item)
            if not self.loop_body(body, inner): break
    def do_try(self, env, body, var, handler, last):
        try:
            try: self.block(body, env)
            except ObjError as e:
                if handler is None: raise
                inner = Env(env); inner.vars[var] = Var(str(e))
                self.block(handler, inner)
        except ObjError:
            if last is None: raise
            self.block(last, env)
    def do_then(self, env, name, cond, yes, no):
        w = Watcher(self, env, cond, yes, no)
        w.vars = [env.find(n) for n in set(names_in(cond))]
        for v in w.vars: v.watchers.append(w)
        env.vars[name] = Var(Module({"stop": w.stop}))
    def do_return(self, env, e): raise Return(None if e is None else self.eval(e, env))
    def do_break(self, env): raise Break()
    def do_continue(self, env): raise Continue()

    # expressions
    def do_lit(self, env, v): return v
    def do_var(self, env, name): return env.find(name).value
    def do_list(self, env, items): return TList(self.eval(x, env) for x in items)
    def do_dict(self, env, pairs): return TDict((self.eval(k, env), self.eval(v, env)) for k, v in pairs)
    def do_record(self, env, pairs): return Record({k[2]: self.eval(v, env) for k, v in pairs})
    def do_not(self, env, e): return not self.truth(e, env)
    def do_neg(self, env, e): return -self.eval(e, env)
    def do_binary(self, env, op, a, b):
        if op == "and": return self.truth(a, env) and self.truth(b, env)
        if op == "or": return self.truth(a, env) or self.truth(b, env)
        return OPS[op](self.eval(a, env), self.eval(b, env))
    def do_address(self, env, e): return self.place(e, env)
    def do_deref(self, env, e): return self.place(("deref", 0, e), env).get()
    def do_index(self, env, obj, key):
        o = self.eval(obj, env)
        if isinstance(o, str): return o[self.eval(key, env)]
        return self.place(("index", 0, ("lit", 0, o), key), env).get()
    def do_field(self, env, obj, name):
        o = self.eval(obj, env)
        if isinstance(o, Foreign):
            return wrap(self, getattr(o.target, name))
        if isinstance(o, Instance):
            if name in o.fields: return o.fields[name].value
            for s in o.cls.body:
                if s[0] == "func" and s[3] == name: return Func(s[2:], o.cls.env, o)
        elif isinstance(o, Record):
            if name in o.fields: return o.fields[name]
        method = method_for(o, name)
        if method: return lambda *a: method(self, o, *a)
        raise ObjError(f"no field {name!r}")
    def do_incr(self, env, target, step):
        place = self.place(target, env); old = place.get()
        place.set(old + step); return old
    def do_call(self, env, fn, args):
        f = self.eval(fn, env)
        values = [self.eval(a, env) for a in args]
        if isinstance(f, Func): return self.call(f, values)
        if not callable(f): raise ObjError("this is not a function")
        return f(*values)
    def call(self, f, values):
        rtype, name, params, body = f.node
        if len(values) != len(params):
            raise ObjError(f"{name} takes {len(params)} args, got {len(values)}")
        env = Env(f.env)
        if f.this: env.vars["self"] = Var(f.this)
        for (t, n), v in zip(params, values): env.vars[n] = Var(v, t)
        result = None
        try:
            for stmt in body: self.eval(stmt, env)
        except Return as r: result = r.value
        return check(rtype, result)
    def do_new(self, env, name, args):
        cls = env.find(name).value
        obj, scope = Instance(cls), Env(cls.env)
        for s in cls.body:
            if s[0] == "declare":
                self.eval(s, scope); obj.fields[s[3]] = scope.vars[s[3]]
        values = [self.eval(a, env) for a in args]
        init = next((s for s in cls.body if s[0] == "func" and s[3] == "init"), None)
        if init: self.call(Func(init[2:], cls.env, obj), values)
        elif values: raise ObjError(f"{name} has no init, so it takes no args")
        return obj
    def do_import(self, env, path, alias):
        dotted = ".".join(path)
        if path[0] == "py" and len(path) > 1:
            return Foreign(self, importlib.import_module(".".join(path[1:])))
        if dotted in MODULES: return Module(MODULES[dotted](self))
        file = os.path.join(self.folder, *path) + ".in"
        if not os.path.isfile(file): raise ObjError(f"no module named {dotted!r}")
        if file not in self.cache:
            child = Interpreter(os.path.dirname(file), self.args)
            child.hook = self.hook
            self.cache[file] = Module(child.exports)   # cached first: allows cycles
            with open(file, encoding="utf-8") as f: child.run_program(f.read())
        return self.cache[file]


def repl():
    interp = Interpreter(os.getcwd())
    env = Env(interp.globals)
    print(f"Obj {VERSION}. Type :quit to leave.")
    pending = ""
    while True:
        try:
            line = input("... " if pending else "obj> ")
        except (EOFError, KeyboardInterrupt):
            print()
            return 0
        if not pending and line == ":quit":
            return 0
        pending += line + "\n"
        try:
            opened = sum((t in ("(", "[", "{")) - (t in (")", "]", "}"))
                         for k, t, _ in lex(pending) if k == "OP")
            if opened > 0:
                continue
            interp.run_program(pending, env)
        except Halt as stop:
            return stop.code
        except ObjError as e:
            if "error(s) found" not in str(e):
                print(e, file=sys.stderr)
        pending = ""


def main(argv):
    sys.setrecursionlimit(10000)
    if len(argv) < 2:
        return repl()
    first = argv[1]
    if first in ("-h", "--help"):
        print(__doc__)
        return 0
    if first == "--version":
        print(f"Obj {VERSION}")
        return 0
    label = first
    try:
        if first == "-c":
            if len(argv) < 3:
                print(__doc__)
                return 2
            label, source, folder, args = "<code>", argv[2], os.getcwd(), argv[3:]
        else:
            with open(first, encoding="utf-8-sig") as handle:
                source = handle.read()
            folder, args = os.path.dirname(os.path.abspath(first)), argv[2:]
        Interpreter(folder, args).run_program(source)
    except Halt as stop:
        return stop.code
    except KeyboardInterrupt:
        print("stopped", file=sys.stderr)
        return 130
    except (ObjError, OSError, RecursionError) as e:
        print(f"{label}: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))