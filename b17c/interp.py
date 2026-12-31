"""The reference interpreter: B17-0's (docs/b17-0.md §8, D28, D56-D59), and B17-1's, the
default subset (docs/b17-1.md §8, D101).

    uv run --no-project b17c/interp.py [--subset 0|1] [--check] [--fuel N] FILE NAME ARG...

runs the def NAME in FILE on the ARGs, each a closed expression such as 5,
(seq-lit 1 2 3) or, in B17-1, (some 5), and prints the run's trace and outcome in
interface 10's text form (D56). It exits 0 on ok, 1 on any other outcome, and 2 when the
run can't start.

run() assumes the program passes tier 0 (WP3). With check=False it is §8: ghost code is
erased. With check=True it also evaluates contracts, invariants, measures, asserts,
ghost locals and ghost-fn calls, and stops at the first clause the run refutes (D57).
A quantifier whose range can't be read off its guard is never assumed (D58). Where a binder has
no finite range, a quantifier is evaluated again with a guard's ghost-fn calls unfolded, or an
equivalence split (D125).

test_def() runs a def on D88's generated inputs with checking on, for L1 (D80, docs/b17-1.md §10).
"""
import itertools
import operator
import signal
import sys
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, replace
from pathlib import Path

from syntax import SUBSET, Form, Int, ParseError, Str, Sym, _head, _print, parse, parse_expr

CORE = parse((Path(__file__).parent / "core.b17").read_bytes(), 0)
CORE1 = parse((Path(__file__).parent / "core1.b17").read_bytes(), 1)  # B17-1's option (docs/b17-1.md §9)
MIN, MAX = -2**63, 2**63 - 1
FUEL, DEPTH = 1_000_000, 1_000  # D59: steps per run, and nested def and ghost-fn calls
KEPT, DRAWS = 100, 10_000       # D88: inputs that satisfy the requires, from at most this many draws
SEARCH = 1_000                  # D125: the workbench's candidates for an ∃'s witness, each time one is evaluated
CPU = 30                        # D128's check 4: CPU seconds a clause may take in verdicts, 5 times what 20M small steps take


class _Unknown:
    def __repr__(self):
        return "UNKNOWN"


UNKNOWN = _Unknown()  # a quantifier whose range can't be read off its guard, and what it touches (D58)
_PENDING = object()  # a call's measure, until its requires hold or a recursive call needs it (D57)


@dataclass(frozen=True)
class Multiset:
    """A ghost multiset: (element, count) pairs in element order, so equal multisets are equal."""
    counts: tuple

    @staticmethod
    def of(counter):
        return Multiset(tuple(sorted(counter.items(), key=lambda c: _key(c[0]))))

    def count(self, x):
        return dict(self.counts).get(x, 0)


class _Deep:
    """A tuple or data value, which may nest without limit: a loop can build a list 100,000
    deep. Its hash is computed once, from its parts' hashes, when it's built, and equality
    walks both values with a stack of its own, so neither recurses through Python's stack."""

    def __post_init__(self):
        try:
            h = hash((type(self).__name__, *self.parts()))
        except _Undecided:  # it holds a set kept as its predicate, which has no hash
            h = None
        object.__setattr__(self, "_hash", h)

    def __hash__(self):
        if self._hash is None:
            raise _Undecided
        return self._hash

    def __eq__(self, other):
        todo = [(self, other)]
        while todo:
            a, b = todo.pop()
            if a is b:
                continue
            if isinstance(a, _Deep):
                if type(a) is not type(b) or (a._hash is not None and b._hash is not None and a._hash != b._hash):
                    return False
                pa, pb = a.parts(), b.parts()
            elif type(a) is tuple:
                if type(b) is not tuple:
                    return False
                pa, pb = a, b
            elif a == b:
                continue
            else:
                return False
            if len(pa) != len(pb):
                return False
            todo += reversed(list(zip(pa, pb)))  # left to right, as Python compares, so a constructor decides first
        return True


@dataclass(frozen=True, eq=False)
class Tup(_Deep):
    """A B17-1 tuple. Sequences and vectors are Python tuples."""
    items: tuple

    def parts(self):
        return self.items


@dataclass(frozen=True, eq=False)
class Data(_Deep):
    """A data value: its constructor's name and its fields' values, in order."""
    ctor: str
    fields: tuple

    def parts(self):
        return (self.ctor, *self.fields)


class Map(dict):
    """A ghost map, never changed once built, so it can be hashed and compared as a value."""

    def __hash__(self):
        return hash(frozenset(self.items()))


class _Undecided(Exception):
    """Comparing or hashing a set kept as its predicate, which only membership can read (§8)."""


class Pred:
    """A set built by iset-of, kept as its membership test, which gives a bool or UNKNOWN.
    Equality with it is unknown, and so is any value holding it in a set, map or multiset."""

    def __init__(self, test, run):
        self.test, self.run = test, run  # the run whose state testing a member uses

    def __eq__(self, other):
        if other is self:
            return True  # every set equals itself, as Python's own identity shortcut in tuples already says
        raise _Undecided

    def __hash__(self):
        raise _Undecided


class _Same:
    """A set kept as its predicate, compared by identity, in a memo key. The key keeps the set
    alive, so no other set takes its id."""

    def __init__(self, v):
        self.v = v

    def __eq__(self, other):
        return isinstance(other, _Same) and self.v is other.v

    def __hash__(self):
        return id(self.v)


def _ident(v):
    """v with each set kept as its predicate replaced by its identity, so it can be hashed.
    Sequences, tuples, data values and a map's values can hold one; anything hashed can't."""
    if isinstance(v, Pred):
        return _Same(v)
    if isinstance(v, Map):
        return Map((k, _ident(x)) for k, x in v.items())
    if isinstance(v, Tup):
        return Tup(_ident(v.items))
    if isinstance(v, Data):
        return Data(v.ctor, _ident(v.fields))
    return tuple(map(_ident, v)) if isinstance(v, tuple) else v


_CLOSE = object()  # where a compound value ends, in _key's walk


def _key(v):
    """An order on values of one type, so that equal collections are built and printed alike:
    compound values by their parts, left to right, a shorter one first. It's a flat list of
    tokens, so comparing two keys never recurses, however deep the values are."""
    if isinstance(v, int):
        return v
    out, todo = [], [v]
    while todo:
        x = todo.pop()
        if x is _CLOSE:
            out.append((0,))
        elif isinstance(x, (int, str)):  # a constructor's name is a str
            out.append((1, x) if isinstance(x, int) else (2, x))
        else:
            parts = (x if isinstance(x, tuple) else x.parts() if isinstance(x, _Deep) else x.counts if isinstance(x, Multiset)
                     else sorted(x, key=_key) if isinstance(x, frozenset) else sorted(x.items(), key=lambda kv: _key(kv[0])))
            out.append((3,))
            todo.append(_CLOSE)
            todo += reversed(parts)
    return out


@dataclass(frozen=True)
class Node:
    """A node's ID: its item, its child-index path within the item (D22), and where it is."""
    item: str
    path: tuple
    pos: tuple

    def __str__(self):
        path = "/" + ".".join(map(str, self.path)) if self.path else ""
        return f"{self.item}{path}@{self.pos[0]}:{self.pos[1]}"


# Outcomes (D56). Each carries the trace up to where the run stopped, and the clauses it
# couldn't evaluate (D58).

@dataclass(frozen=True)
class Ok:
    results: tuple
    trace: tuple = ()
    unchecked: tuple = ()


@dataclass(frozen=True)
class Panic:
    message: str
    trace: tuple = ()
    unchecked: tuple = ()


@dataclass(frozen=True)
class Err:
    """§8's stuck state. reason is the §9 family whose goal rules it out: OVERFLOW, DIV or BOUNDS."""
    reason: str
    node: Node
    detail: str
    trace: tuple = ()
    unchecked: tuple = ()


@dataclass(frozen=True)
class Contract:
    """check=True only: clause, checked at node, fails for this run. kind is its §9 family (D57)."""
    kind: str
    clause: Node
    node: Node
    detail: str
    trace: tuple = ()
    unchecked: tuple = ()


@dataclass(frozen=True)
class Limit:
    """The run used up its steps or its call depth (D59). Not an outcome of §8."""
    kind: str
    node: Node
    trace: tuple = ()
    unchecked: tuple = ()


@dataclass(frozen=True)
class Unchecked:
    """A clause that came out unknown at node, so it was neither trusted nor refuted (D58)."""
    kind: str
    clause: Node
    node: Node


def run(module, name, args, check=False, fuel=FUEL, depth=DEPTH, subset=SUBSET):
    """Run the def name of module (a tree, or source text) on args per §8, or with check=True
    with its contracts evaluated too (D57). Args are bools, ints, tuples (or lists) for
    sequences, and in B17-1 Tups and Datas."""
    if not isinstance(module, Form):
        module = parse(module, subset)
    p = _Program(module, subset)
    fn = p.fns.get(name)
    if fn is None or fn.kind != "def":
        raise ValueError(f"no def named {name!r}")
    args = tuple(_value(a) for a in args)
    if len(args) != len(fn.params):
        raise ValueError(f"{name} takes {len(fn.params)} argument{'' if len(fn.params) == 1 else 's'}, "
                         f"got {len(args)}")
    r = _Run(p, check, fuel, depth)
    with _deep(depth):
        for a, t, param in zip(args, fn.types, fn.params):
            if not p.fits(a, t, {}):
                raise ValueError(f"argument {param}: {_term(a)} is not a value of type {_print(t)}")
        try:
            out = Ok(r.invoke(fn, args, fn.item))
        except _Stop as e:
            out = e.outcome
        except _Unbound as e:
            raise ValueError(f"'{e.name}' at {e.node} {e.why}") from None
    return replace(out, trace=tuple(r.trace), unchecked=tuple(r.unchecked))


def value(module, text, subset=SUBSET):
    """The value of a closed expression, such as a command-line argument, in ghost context."""
    tree = parse_expr(text, subset)
    r = _Run(_Program(module, subset), True, FUEL, DEPTH)
    with _deep(DEPTH):
        try:
            v = r.eval(tree, {}, True)
        except _Stop as e:
            raise ValueError(f"{text}: {text_of(e.outcome)}") from None
        except _Unbound as e:  # here the argument is at fault, not the program
            raise ValueError(f"{text}: '{e.name}' {e.why.split(';')[0]}") from None
    if v is UNKNOWN:
        raise ValueError(f"{text}: its value can't be computed (D58)")
    return v


def text_of(out):
    """Interface 10's text form (D56): a line per print, then unchecked clauses, then the outcome."""
    lines = [f"print {_term(v)}" for v in out.trace]
    lines += [f"unchecked {u.kind} {u.clause} at {u.node}" for u in out.unchecked]
    if isinstance(out, Ok):
        last = " ".join(["ok"] + [_term(v) for v in out.results])
    elif isinstance(out, Panic):
        last = "panic " + _print(Str(out.message))
    elif isinstance(out, Err):
        last = f"err {out.reason} at {out.node}: {out.detail}"
    elif isinstance(out, Contract):
        last = f"contract {out.kind} {out.clause} at {out.node}: {out.detail}"
    else:
        last = f"limit {out.kind} at {out.node}"
    return "\n".join(lines + [last])


def _term(v):
    """A value as a term, built with a stack of its own, so a value nested to any depth prints.
    The stack holds values still to print and, as strings, text to print as it is."""
    out, todo = [], [v]
    while todo:
        x = todo.pop()
        if isinstance(x, str):
            out.append(x)
            continue
        if x is True or x is False:
            out.append("true" if x else "false")
            continue
        if isinstance(x, int):
            out.append(str(x))
            continue
        if isinstance(x, Map):  # (map-lit (k v) ...)
            todo.append(")")
            for k in reversed(sorted(x, key=_key)):
                todo += [")", x[k], " ", k, "(", " "]
            todo.append("(map-lit")
            continue
        head, parts = (("seq-lit", x) if isinstance(x, tuple) else
                       ("multiset", [tuple(y for y, n in x.counts for _ in range(n))]) if isinstance(x, Multiset) else
                       ("tuple", x.items) if isinstance(x, Tup) else
                       (x.ctor, x.fields) if isinstance(x, Data) else
                       ("iset-lit", sorted(x, key=_key)) if isinstance(x, frozenset) else (None, ()))
        if head is None:
            out.append("unknown")
            continue
        todo.append(")")
        for y in reversed(parts):
            todo += [y, " "]
        todo.append("(" + head)
    return "".join(out)


def _value(a):
    return tuple(_value(x) for x in a) if isinstance(a, (list, tuple)) else a


def _rank(v):
    """A data value's height (§8): 0 with no data value directly inside it, and otherwise one
    more than the greatest rank among those, which its fields reach through tuples and sequences."""
    r, todo = 0, list(v.fields)
    while todo:
        x = todo.pop()
        if isinstance(x, Data):
            r = max(r, _rank(x) + 1)
        elif isinstance(x, Tup):
            todo += x.items
        elif isinstance(x, tuple):
            todo += x
    return r


def _not(p):
    return UNKNOWN if p is UNKNOWN else not p


def _and(p, q):
    """Three-valued and, for set operations on predicates, which evaluate both sides."""
    if p is False or q is False:
        return False
    return UNKNOWN if p is UNKNOWN or q is UNKNOWN else True


@contextmanager
def _deep(depth):
    """Room on Python's stack for depth nested calls; the limit that counts is D59's, not Python's."""
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(max(old, 300 * (depth + 1)))
    try:
        yield
    finally:
        sys.setrecursionlimit(old)


# The program.

@dataclass(frozen=True)
class _Fn:
    """What running needs from a def and its spec (D39), a ghost-fn or a lemma."""
    kind: str
    name: str
    item: Form
    params: tuple    # names
    types: tuple     # their types
    results: tuple   # a def's result names
    requires: tuple
    ensures: tuple
    decreases: object  # an expression, or None
    body: object       # statements, or a ghost-fn's expression


def _clauses(item, head):
    """The arguments of item's clauses with this head, in order."""
    return tuple(a for c in item.items[2:] if _head(c) == head for a in c.items[1:])


def _one(item, head):
    args = _clauses(item, head)
    return args[0] if args else None


def _names(params):
    return tuple(p.items[0].text for p in params)


def _types(params):
    return tuple(p.items[1] for p in params)


class _Program:
    """A module's runnable items and data types, with the core library's, and the ID of every node (D56)."""

    def __init__(self, module, subset=SUBSET):
        self.fns, self.ids, specs, defs = {}, {}, {}, {}
        self.later = {}  # a loop -> the nodes it checks again after each pass
        self.sub, self.datas, self.ctors = subset, {}, {}  # data name -> item; constructor -> (item, field names)
        self.orig, self.rewrites = {}, {}  # D125: id(copy) -> the node it copies; a quantifier's rewritten forms
        for m in (CORE, CORE1, module) if subset else (CORE, module):
            for item in m.items[3:]:
                kind, name = item.items[0].text, item.items[1].text
                self._index(item, f"{kind} {name}", ())
                if kind == "data":
                    self.datas[name] = item
                    for c in item.items[3:]:
                        self.ctors[c.items[0].text] = (item, _names(c.items[1:]))
                elif kind == "spec":
                    specs[name] = item
                elif kind == "def":
                    defs[name] = item
                elif kind == "ghost-fn":
                    ps = item.items[2].items
                    self.fns[name] = _Fn(kind, name, item, _names(ps), _types(ps), (),
                                         _clauses(item, "requires"), (), _one(item, "decreases"),
                                         _one(item, "body"))
                else:
                    ps = _clauses(item, "params")
                    self.fns[name] = _Fn(kind, name, item, _names(ps), _types(ps), (),
                                         _clauses(item, "requires"), _clauses(item, "ensures"),
                                         _one(item, "decreases"), _clauses(item, "body"))
        for name, item in defs.items():
            if name not in specs:
                raise ValueError(f"def {name} has no spec; the program doesn't pass tier 0 (E-TYPE-002)")
            spec = specs[name]
            ps = _clauses(spec, "params")
            self.fns[name] = _Fn("def", name, item, _names(ps), _types(ps),
                                 _names(_clauses(spec, "returns")), _clauses(spec, "requires"),
                                 _clauses(spec, "ensures"), _one(item, "decreases"), _clauses(item, "body"))

    def _index(self, x, item, path):
        self.ids[id(x)] = (item, path)
        if isinstance(x, Form):
            for k, c in enumerate(x.items):
                self._index(c, item, path + (k,))

    def node(self, x):
        x = self.orig.get(id(x), x)
        item, path = self.ids.get(id(x), ("argument", ()))
        return Node(item, path, x.pos)

    def subst(self, x, names):
        """x with each free name in names replaced by its Sym, and each name x binds renamed to a fresh
        one, so nothing is captured (D125). Each copy stands for the node it copies, in IDs and L1's keys."""
        if isinstance(x, Sym):
            return names.get(x.text, x)
        if not isinstance(x, Form) or not x.items:
            return x
        h, items = _head(x), list(x.items)

        def bind(decl):  # a binder's declaration, (NAME type) or NAME, renamed in the scope that follows
            sym = decl.items[0] if isinstance(decl, Form) else decl
            new = self.copy(Sym(f"{sym.text}#{len(self.orig)}", sym.pos), sym)
            names[sym.text] = new
            return self.copy(Form((new, *decl.items[1:]), decl.pos, decl.end), decl) if isinstance(decl, Form) else new
        names = dict(names)
        if h in ("forall", "exists", "iset-of"):  # (q ((NAME type)+) e)
            items[1] = self.copy(Form(tuple(bind(b) for b in x.items[1].items), x.items[1].pos, x.items[1].end), x.items[1])
            items[2] = self.subst(x.items[2], names)
        elif h == "seq-build":  # (seq-build e (fn (NAME) e))
            f = x.items[2]
            items[1] = self.subst(x.items[1], names)
            ps = self.copy(Form((bind(f.items[1].items[0]),), f.items[1].pos, f.items[1].end), f.items[1])
            items[2] = self.copy(Form((f.items[0], ps, self.subst(f.items[2], names)), f.pos, f.end), f)
        elif h == "match":  # (match e (case (C NAME*) e)+), each arm's names its own
            items[1] = self.subst(x.items[1], names)
            for k, c in enumerate(x.items[2:], 2):
                arm, pat = dict(names), c.items[1]
                pat = self.copy(Form((pat.items[0], *[bind(n) for n in pat.items[1:]]), pat.pos, pat.end), pat)
                items[k] = self.copy(Form((c.items[0], pat, self.subst(c.items[2], names)), c.pos, c.end), c)
                names = arm
        else:
            items = [self.subst(c, names) for c in x.items]
        return self.copy(Form(tuple(items), x.pos, x.end), x)

    def copy(self, new, old):
        self.orig[id(new)] = self.orig.get(id(old), old)
        self.rewrites[id(new)] = new  # kept, so its id is never reused
        return new

    def again(self, s):
        """The ids of the nodes that loop s checks again after each pass: its condition's and its
        invariants'. goals.py checks them twice too, so a goal there is #2 the second time (D63)."""
        if id(s) not in self.later:
            out, todo = set(), [s.items[1], *(c.items[1] for c in s.items[2:] if _head(c) == "invariant")]
            while todo:
                x = todo.pop()
                out.add(id(x))
                todo += x.items if isinstance(x, Form) else []
            self.later[id(s)] = out
        return self.later[id(s)]

    def fits(self, v, t, params):
        """Whether v is a value of the type t, a spec's parameter type, whose type parameters
        params maps to their (type, params) (§3)."""
        if isinstance(t, Sym) and t.text in params:
            return self.fits(v, *params[t.text])
        if isinstance(t, Sym) and t.text == "bool":
            return type(v) is bool
        if isinstance(t, Sym) and t.text in ("int", "i64"):
            return type(v) is int and (t.text == "int" or MIN <= v <= MAX)
        h, args = (t.text, ()) if isinstance(t, Sym) else (t.items[0].text, t.items[1:])
        if h == "tuple":
            return type(v) is Tup and len(v.items) == len(args) and all(self.fits(x, u, params)
                                                                        for x, u in zip(v.items, args))
        if h in ("vec", "seq", "ref"):
            inner = args[0].items[1] if h == "ref" else args[0]
            return type(v) is tuple and all(self.fits(x, inner, params) for x in v)
        item = self.datas.get(h)
        if item is None or type(v) is not Data or self.ctors.get(v.ctor, (None,))[0] is not item:
            return False
        inner = {a.text: (u, params) for a, u in zip(item.items[2].items, args)}
        (c,) = [c for c in item.items[3:] if c.items[0].text == v.ctor]
        return len(v.fields) == len(c.items) - 1 and all(self.fits(x, f.items[1], inner) for x, f in zip(v.fields, c.items[1:]))


class _Stop(Exception):
    """Ends a run with an outcome other than ok."""

    def __init__(self, outcome):
        self.outcome = outcome


class _Unbound(Exception):
    """A name with nothing to run: undefined (a program that fails tier 0, or a bad argument),
    or a spec with no def."""

    def __init__(self, name, node, why="isn't defined"):
        self.name, self.node, self.why = name, node, why


# Running. Values are bools, ints, tuples (sequences) and Multisets, and in B17-1 Tups, Datas,
# Maps, frozensets and Preds (sets); UNKNOWN only in ghost code.
# Expressions are evaluated with g, true in ghost context: integers are unbounded there and a
# failed goal is a contract outcome, while in runtime context integers are i64 and a failed
# goal is err. Recursive paths avoid generator calls, which would use C stack (D59).

class _Run:
    def __init__(self, program, check, fuel, depth):
        self.p, self.check, self.fuel, self.depth = program, check, fuel, depth
        self.trace = []
        self.unchecked = {}  # Unchecked -> None: first-seen order, each once
        self.frames = []     # [fn, measure] of every def and ghost-fn call in progress
        self.memo = {}       # (ghost-fn name, args) -> value; ghost-fns are pure
        self.active = set()  # (ghost-fn name, args) of the ghost-fn calls in progress
        self.clause = None   # the clause being evaluated, to which a failure inside it belongs
        self.seen = None     # for L1's tests: goal key -> whether it held, each time one is evaluated (D80)
        self.again = None    # while a loop checks its condition or invariants after a pass, the nodes they hold
        self.search = 0      # D125's rule 3: candidates for an unbounded ∃'s witness, in the workbench only
        self.soft = False    # D125's rule 4: running out of fuel makes a quiet evaluation undefined, not a limit
        self.exprs = _EXPRS | _EXPRS_1 if program.sub else _EXPRS  # B17-0 may name a ghost-fn union (D101)

    def tick(self, x):
        self.fuel -= 1
        if self.fuel < 0:
            raise _Stop(Limit("steps", self.p.node(x)))

    def saw(self, family, x, clause=None, held=True):
        """The goal (family, x, clause) was evaluated, keyed as verify.py keys goals.py's goals: the
        second of its name when a loop checks it after a pass. A loop's INV goals are one each."""
        if self.seen is not None:
            x, clause = self.p.orig.get(id(x), x), self.p.orig.get(id(clause), clause)
            again = self.again is not None and id(x) in self.again and not family.startswith("INV-")
            self.seen[family, id(x), None if clause is None else id(clause), 2 if again else 1] = held

    def fail(self, reason, x, detail, g):
        self.saw(reason, x, held=False)
        node = self.p.node(x)
        if g:
            clause = self.p.node(self.clause) if self.clause is not None else node
            raise _Stop(Contract(reason, clause, node, detail))
        raise _Stop(Err(reason, node, detail))

    def note(self, kind, clause, site):
        self.unchecked[Unchecked(kind, self.p.node(clause), self.p.node(site))] = None

    # Statements return the results of a return, or None to continue.

    def invoke(self, fn, args, site):
        """Call def fn: its requires on entry, its measure if recursive, then its body (D57)."""
        env, depth = dict(zip(fn.params, args)), len(self.frames)
        try:
            self.enter(fn, env, site)
            r = self.block(fn.body, env)
        finally:
            del self.frames[depth:]  # also when a failure inside is caught and the run goes on
        if r is None:
            raise ValueError(f"def {fn.name} ended without return or panic; it doesn't pass tier 0 (E-RET-001)")
        return r

    def block(self, stmts, env):
        for s in stmts:
            r = self.stmt(s, env)
            if r is not None:
                return r
        return None

    def stmt(self, s, env):
        self.tick(s)
        it = s.items
        h = it[0].text
        if h in ("let", "let-mut"):
            if isinstance(it[1], Form):  # (let ((x T) ...) (call f e*)), one name per result (D43)
                for p, v in zip(it[1].items, self.call(it[2], env)):
                    env[p.items[0].text] = v
            elif _head(it[3]) == "replace":  # (let x T (replace p e)): p's old value, with e left in its place
                x = it[3]
                root, steps = self.place(x.items[1], env)
                v, old = self.eval(x.items[2], env, False), []
                env[root] = self.put(env[root], steps, lambda o: old.append(o) or v)
                env[it[1].text] = old[0]
            else:
                env[it[1].text] = self.eval(it[3], env, False)
        elif h == "set":
            env[it[1].text] = self.eval(it[2], env, False)
        elif h == "set-idx":
            root, steps = self.place(it[1], env)
            i, v = self.eval(it[2], env, False), self.eval(it[3], env, False)

            def store(old):
                if not 0 <= i < len(old):
                    self.fail("BOUNDS", s, f"(set-idx {_print(it[1])} {i} ...) on a vector of length {len(old)}", False)
                self.saw("BOUNDS", s)
                return old[:i] + (v,) + old[i + 1:]
            env[root] = self.put(env[root], steps, store)
        elif h == "push":
            root, steps = self.place(it[1], env)
            v = self.eval(it[2], env, False)

            def grow(old):  # D114
                if len(old) >= MAX:
                    self.fail("OVERFLOW", s, f"(push {_print(it[1])} ...) on a vector of length {len(old)}", False)
                self.saw("OVERFLOW", s)
                return old + (v,)
            env[root] = self.put(env[root], steps, grow)
        elif h == "if":
            return self.stmt(it[2] if self.eval(it[1], env, False) else it[3], env)
        elif h == "match":
            return self.stmt(self.arm(s, self.eval(it[1], env, False), env), env)
        elif h == "forall":
            pass  # its binders range over whole types, so the run checks nothing (§8)
        elif h == "obtain":
            if self.check:  # the run finds no witness (§8), so the ∃ is unchecked and its binders unknown
                self.note("ASSERT", it[2], s)
                for b in it[1].items:
                    env[b.items[0].text] = UNKNOWN
        elif h == "block":
            return self.block(it[1:], env)
        elif h == "while":
            return self.loop(s, env)
        elif h == "call":
            self.call(s, env)
        elif h == "return":
            vals = tuple([self.eval(e, env, False) for e in it[1:]])
            if self.check:
                fn = self.frames[-1][0]
                post = {p: env[p] for p in fn.params}  # parameters are immutable, so these are their entry values
                post.update(zip(fn.results, vals))
                for e in fn.ensures:
                    self.holds("POST", e, post, s)
            return vals
        elif h == "panic":
            raise _Stop(Panic(it[1].value))
        elif h == "print":
            self.trace.append(self.eval(it[1], env, False))
        elif self.check:  # assert, ghost-let, ghost-let-mut and ghost-set, erased without check
            if h == "assert":
                self.holds("ASSERT", it[1], env, s)
            else:
                env[it[1].text] = self.ghost(it[-1], env)
        return None

    def place(self, p, env):
        """Place p's root, and its steps from the root out as (form, index), with each index
        evaluated in source order (§5 rule 3)."""
        forms = []
        while isinstance(p, Form):
            forms.append(p)
            p = p.items[1]
        return p.text, [(f, self.eval(f.items[2], env, False) if f.items[0].text == "idx" else None)
                        for f in reversed(forms)]

    def put(self, v, steps, change):
        """v with the part at steps replaced by change(part), as a new value (§8)."""
        if not steps:
            return change(v)
        (f, i), rest = steps[0], steps[1:]
        h = f.items[0].text
        if h == "idx":
            if not 0 <= i < len(v):
                self.fail("BOUNDS", f, f"(idx {_print(f.items[1])} {i}) on a vector of length {len(v)}", False)
            self.saw("BOUNDS", f)
            return v[:i] + (self.put(v[i], rest, change),) + v[i + 1:]
        if h == "get":
            k = f.items[2].value
            return Tup(v.items[:k] + (self.put(v.items[k], rest, change),) + v.items[k + 1:])
        k = self.slot(v, f, False)
        return Data(v.ctor, v.fields[:k] + (self.put(v.fields[k], rest, change),) + v.fields[k + 1:])

    def slot(self, v, x, g):
        """The index in data value v of x's field, where x is (field e F): FIELD if v's constructor lacks it."""
        names, f = self.p.ctors[v.ctor][1], x.items[2].text
        if f not in names:
            self.fail("FIELD", x, f"a {v.ctor} value has no field {f}", g)
        self.saw("FIELD", x)
        return names.index(f)

    def arm(self, x, v, env):
        """The arm of match x for v, with its pattern's names bound to v's parts (§8)."""
        for c in x.items[2:]:
            pat = c.items[1]
            if type(v) is Tup or pat.items[0].text == v.ctor:
                for name, part in zip(pat.items[1:], v.items if type(v) is Tup else v.fields):
                    env[name.text] = part
                return c.items[2]

    def loop(self, s, env):
        """§9's while rule, run: invariants on entry and after each normal pass, and a measure
        that is >= 0 whenever the condition holds and drops across each normal pass (D57)."""
        it = s.items
        invs = [c.items[1] for c in it[2:] if _head(c) == "invariant"]
        dec = [c.items[1] for c in it[2:] if _head(c) == "decreases"][0]
        body = [c for c in it[2:] if _head(c) not in ("invariant", "decreases")]
        if self.check:
            for e in invs:
                self.holds("INV-ENTRY", e, env, s)
        again = None
        while True:
            self.again = again  # no statement runs inside a condition, so nothing resets it early
            c = self.eval(it[1], env, False)
            self.again = None
            if not c:
                break
            d0 = self.measure(dec, env, s) if self.check else None
            r = self.block(body, env)
            if r is not None:
                return r
            again = self.p.again(s) if self.seen is not None else None
            if self.check:
                self.again = again
                for e in invs:
                    self.holds("INV-KEEP", e, env, s)
                self.again = None
                if d0 is not None:
                    d = self.ghost(dec, env)
                    if d is UNKNOWN:
                        self.note("TERM", dec, s)
                    elif not d < d0:
                        self.saw("TERM", dec, s, held=False)
                        raise _Stop(Contract("TERM", self.p.node(dec), self.p.node(s),
                                             f"the measure went from {d0} to {d}"))
                    else:
                        self.saw("TERM", dec, s)
        return None

    def measure(self, dec, env, s):
        d = self.ghost(dec, env)
        if d is UNKNOWN:
            self.note("TERM", dec, s)
            return None
        if d < 0:
            self.saw("TERM", dec, held=False)
            raise _Stop(Contract("TERM", self.p.node(dec), self.p.node(s),
                                 f"the measure is {d} while the loop condition holds"))
        self.saw("TERM", dec)
        return d

    def call(self, c, env):
        """(call f e*): a def's results, or () for a lemma, whose body never runs (D57)."""
        fn = self.p.fns.get(c.items[1].text)
        if fn is None:  # calls are modular (§7), so a spec need not have a def until it runs
            raise _Unbound(c.items[1].text, self.p.node(c), "is a spec with no def to run")
        if fn.kind == "lemma":
            if self.check:
                lenv = dict(zip(fn.params, [self.ghost(a, env) for a in c.items[2:]]))
                for e in fn.requires:
                    self.holds("PRE", e, lenv, c)
                for e in fn.ensures:
                    self.holds("POST", e, lenv, c, (fn.item, e))  # the lemma's own goal
            return ()
        return self.invoke(fn, [self.eval(a, env, False) for a in c.items[2:]], c)

    def holds(self, kind, e, env, site, goal=None):
        """Check clause e at site: false ends the run (D57); unknown is recorded, not assumed (D58)."""
        x, clause = goal or ((e, None) if kind.startswith("INV") else (site, None) if kind == "ASSERT" else (site, e))
        v = self.ghost(e, env)
        if v is UNKNOWN:
            self.note(kind, e, site)
        elif not v:
            self.saw(kind, x, clause, held=False)
            raise _Stop(Contract(kind, self.p.node(e), self.p.node(site), f"{_print(e)} is false"))
        else:
            self.saw(kind, x, clause)

    def ghost(self, e, env):
        """e's value in ghost context, with any failure inside it charged to e."""
        saved, self.clause = self.clause, e
        try:
            return self.eval(e, env, True)
        finally:
            self.clause = saved

    def quiet(self, e, env):
        """e's value in ghost context, or None where it's undefined or unknown, without failing.
        This evaluates no goal: it may run where a goal's guard doesn't hold."""
        seen, self.seen = self.seen, None
        try:
            v = self.ghost(e, env)
        except _Stop as stop:
            if isinstance(stop.outcome, Limit) and not self.soft:
                raise
            return None
        finally:
            self.seen = seen
        return None if v is UNKNOWN else v

    def enter(self, fn, env, site):
        """Push fn's frame for the call at site, then check fn's requires and, at a recursive
        call, its measure (D57). The frame goes first so that a recursive call inside the
        requires is seen as one. False when a ghost-fn's requires is unknown, so it can't run."""
        if len(self.frames) >= self.depth:
            raise _Stop(Limit("depth", self.p.node(site)))
        caller = self.frames[-1] if self.frames else None
        frame = [fn, _PENDING if self.check and fn.decreases is not None else None, env]
        self.frames.append(frame)
        if not self.check:
            return True
        for e in fn.requires:
            v = self.ghost(e, env)
            if v is UNKNOWN:
                self.note("PRE", e, site)
                if fn.kind == "ghost-fn":
                    return False
            elif not v:
                self.saw("PRE", site, e if fn.kind == "def" else None, held=False)
                raise _Stop(Contract("PRE", self.p.node(e), self.p.node(site), f"{_print(e)} is false"))
            elif fn.kind == "def":
                self.saw("PRE", site, e)
        if fn.kind != "def":  # a ghost-fn's requires are one goal, p!NAME
            self.saw("PRE", site)
        if fn.decreases is not None:
            if frame[1] is None or frame[1] is _PENDING:  # unneeded, or undefined, before the requires held
                m = self.ghost(fn.decreases, env)
                if m is UNKNOWN:
                    self.note("TERM", fn.decreases, site)
                else:
                    frame[1] = m
            if caller is not None and caller[0] is fn:
                self.term(fn, frame[1], self.old(caller), site)
        return True

    def old(self, frame):
        """A caller's measure, evaluated quietly when a recursive call inside its requires first
        needs it, so a measure defined only under the requires is never evaluated early (D57)."""
        if frame[1] is _PENDING:
            frame[1] = self.quiet(frame[0].decreases, frame[2])
        return frame[1]

    def term(self, fn, m, old, site):
        """At a recursive call: 0 <= m < old, each half checked where its values are known (D57)."""
        if m is None:
            return  # recorded as unchecked already
        if m < 0 or (old is not None and m >= old):
            source = "" if old is None else f" from measure {old}"
            self.saw("TERM", site, held=False)
            raise _Stop(Contract("TERM", self.p.node(fn.decreases), self.p.node(site),
                                 f"the measure is {m} at a recursive call{source}"))
        if old is None:
            self.note("TERM", fn.decreases, site)
        else:
            self.saw("TERM", site)

    # Expressions.

    def var(self, x, env):
        if x.text not in env:
            raise _Unbound(x.text, self.p.node(x), "isn't defined; the program doesn't pass tier 0")
        return env[x.text]

    def eval(self, x, env, g):
        self.tick(x)
        if isinstance(x, Int):
            return x.value
        if isinstance(x, Sym):
            if x.text == "true":
                return True
            if x.text == "false":
                return False
            return self.var(x, env)
        h = x.items[0].text
        try:
            if h in _BINARY:
                return self.binary(h, x, env, g)
            method = self.exprs.get(h) or (_Run.construct if h in self.p.ctors else _Run.apply)
            return method(self, x, env, g)
        except _Undecided:  # an operation that compares or hashes a set kept as its predicate (§8)
            return UNKNOWN

    def operands(self, x, env, g):
        """The values of x's operands, left to right, or None if one is unknown."""
        vals = [self.eval(a, env, g) for a in x.items[1:]]
        return None if any(v is UNKNOWN for v in vals) else vals

    def binary(self, h, x, env, g):
        a = self.eval(x.items[1], env, g)
        if h in ("and", "or", "=>"):  # the right operand only when the left doesn't decide (§7)
            if a is UNKNOWN:
                return UNKNOWN  # the right one may be guarded by the left (D58)
            if h == "and" and not a:
                return False
            if h == "or" and a:
                return True
            if h == "=>" and not a:
                return True
            return self.eval(x.items[2], env, g)
        b = self.eval(x.items[2], env, g)
        if a is UNKNOWN or b is UNKNOWN:
            return UNKNOWN
        if h == "==":
            return a == b
        if h == "!=":
            return a != b
        if h == "<":
            return a < b
        if h == "<=":
            return a <= b
        if h == ">":
            return a > b
        if h == ">=":
            return a >= b
        if h in ("/", "%"):
            if b == 0:
                self.fail("DIV", x, f"({h} {a} 0) divides by zero", g)
            if not g and a == MIN and b == -1:
                self.fail("DIV", x, f"({h} {a} -1) leaves i64", g)
            self.saw("DIV", x)
            q = abs(a) // abs(b) if (a < 0) == (b < 0) else -(abs(a) // abs(b))  # toward zero (D37)
            return q if h == "/" else a - b * q  # so % takes the dividend's sign
        r = a + b if h == "+" else a - b if h == "-" else a * b
        if not g and not MIN <= r <= MAX:
            self.fail("OVERFLOW", x, f"({h} {a} {b}) = {r} leaves i64", g)
        self.saw("OVERFLOW", x)
        return r

    def e_not(self, x, env, g):
        a = self.eval(x.items[1], env, g)
        return UNKNOWN if a is UNKNOWN else not a

    def e_neg(self, x, env, g):
        a = self.eval(x.items[1], env, g)
        if a is UNKNOWN:
            return UNKNOWN
        if not g and a == MIN:
            self.fail("OVERFLOW", x, f"(neg {a}) leaves i64", g)
        self.saw("OVERFLOW", x)
        return -a

    def e_if(self, x, env, g):
        c = self.eval(x.items[1], env, g)
        if c is UNKNOWN:
            return UNKNOWN
        return self.eval(x.items[2] if c else x.items[3], env, g)

    def e_len(self, x, env, g):
        s = self.eval(x.items[1], env, g)
        return UNKNOWN if s is UNKNOWN else len(s)

    def e_idx(self, x, env, g):
        v = self.operands(x, env, g)
        if v is None:
            return UNKNOWN
        s, i = v
        if not 0 <= i < len(s):
            self.fail("BOUNDS", x, f"(idx s {i}) on a sequence of length {len(s)}", g)
        self.saw("BOUNDS", x)
        return s[i]

    def e_borrow(self, x, env, g):
        return self.var(x.items[1], env)  # a slice is the vector's value

    def e_vec_new(self, x, env, g):
        return ()

    def e_seq_build(self, x, env, g):
        n = self.eval(x.items[1], env, g)
        if n is UNKNOWN:
            return UNKNOWN
        if n < 0:
            self.fail("BOUNDS", x, f"(seq-build {n} ...) has a negative length", g)
        self.saw("BOUNDS", x)
        fn = x.items[2]
        i, body, inner, out = fn.items[1].items[0].text, fn.items[2], dict(env), []
        for k in range(n):  # exactly 0 <= i < n (D38)
            inner[i] = k
            v = self.eval(body, inner, g)
            if v is UNKNOWN:
                return UNKNOWN
            out.append(v)
        return tuple(out)

    def e_seq_lit(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else tuple(v)

    def e_take(self, x, env, g):
        v = self.operands(x, env, g)
        if v is None:
            return UNKNOWN
        s, k = v
        if not 0 <= k <= len(s):
            self.fail("BOUNDS", x, f"({x.items[0].text} s {k}) on a sequence of length {len(s)}", g)
        self.saw("BOUNDS", x)
        return s[:k] if x.items[0].text == "take" else s[k:]

    def e_concat(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else v[0] + v[1]

    def e_last(self, x, env, g):
        s = self.eval(x.items[1], env, g)
        if s is UNKNOWN:
            return UNKNOWN
        if not s:
            self.fail("BOUNDS", x, "(last s) of an empty sequence", g)
        self.saw("BOUNDS", x)
        return s[-1]

    def e_contains(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else self.member(*v)

    def member(self, s, y):
        """Whether y is in sequence s, or in set s, or a key of map s. A set kept as its predicate
        by another run, as D126's reading may meet, is unknown, so that no run spends another's state."""
        if isinstance(s, Pred):
            return s.test(y) if s.run is self else UNKNOWN
        return y in s

    def e_multiset(self, x, env, g):
        s = self.eval(x.items[1], env, g)
        return UNKNOWN if s is UNKNOWN else Multiset.of(Counter(s))

    def e_msum(self, x, env, g):
        v = self.operands(x, env, g)
        if v is None:
            return UNKNOWN
        return Multiset.of(Counter(dict(v[0].counts)) + Counter(dict(v[1].counts)))

    def e_occurrences(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else v[0].count(v[1])  # a sequence's count, or a multiset's

    def e_quantifier(self, x, env, g):
        """forall or exists over the ranges its guard gives its binders, at every point (D58, D102).
        Where a binder has no finite range, it's evaluated again by D125's rules."""
        q, binders, body = x.items[0].text, x.items[1].items, x.items[2]
        names = [b.items[0].text for b in binders]
        types = {b.items[0].text: b.items[1] for b in binders}
        ints, bools, seqs = _kinds(names, types)
        if q == "forall":
            guard = body.items[1] if _head(body) == "=>" else None
        else:
            guard = body if _head(body) == "and" else None
        seen = [False, False, False]  # a point that decides the result; a point or range that's unknown; a binder with no finite range
        self.points(q == "exists", names, ints, bools, seqs, [] if guard is None else _conjuncts(guard), body, dict(env), 0,
                    seen)
        if seen[0]:
            return q == "exists"  # forall has a false point, or exists a true one
        if not seen[2]:
            return UNKNOWN if seen[1] else q == "forall"
        if q == "forall" and _head(body) == "==":
            return self.split(names, ints, bools, seqs, body, env)
        v = self.unfolded(x, q, names, types, guard, body, env)
        if v is UNKNOWN and q == "exists" and self.search:
            return self.witness(x, env)
        return v

    def points(self, want, names, ints, bools, seqs, guard, body, env, k, seen, adaptive=False):
        """Evaluate body at every point, fixing the binders in order. Points after the result
        is decided are still evaluated, so that an undefined one is found (D58). Adaptive, the
        next binder is the first whose range is finite with those before it fixed (D125)."""
        if k == len(names):
            v = self.eval(body, env, True)
            if v is UNKNOWN:
                seen[1] = True
            elif v == want:
                seen[0] = True
            return
        for j in range(k, len(names) if adaptive else k + 1):
            x = names[j]
            values = (False, True) if x in bools else self.span(x, names[k:], ints, guard, env, seqs)
            if values is not None:
                names = names[:k] + [x] + names[k:j] + names[j + 1:]
                break
        else:
            seen[1] = seen[2] = True
            return
        for v in values:
            env[x] = v
            self.points(want, names, ints, bools, seqs, guard, body, env, k + 1, seen, adaptive)

    def unfolded(self, x, q, names, types, guard, body, env):
        """D125's rule 1: the guard's calls to a ghost-fn with no requires, measure or recursion, each
        argument a binder or a variable that isn't unknown, replaced by its body, and in a forall each
        ∃ among the conjuncts made more binders, with binders fixed adaptively. Unknown if nothing unfolds.
        An ∃'s body is its guard here even when it's one call (D126)."""
        unknown = tuple(sorted(n for n, v in env.items() if v is UNKNOWN))
        if (id(x), unknown) not in self.p.rewrites:
            todo = _conjuncts(body) if q == "exists" else [] if guard is None else _conjuncts(guard)
            types, out, changed = dict(types), [], False
            while todo:
                c = todo.pop(0)
                fn = self.p.fns.get(c.items[0].text) if isinstance(c, Form) and isinstance(c.items[0], Sym) else None
                if (fn is not None and fn.kind == "ghost-fn" and not fn.requires and fn.decreases is None
                        and not _mentions(fn.body, {fn.name})
                        and all(isinstance(a, Sym) and (a.text in types or a.text in env and env[a.text] is not UNKNOWN)
                                for a in c.items[1:])):
                    todo[:0] = _conjuncts(self.p.subst(fn.body, dict(zip(fn.params, c.items[1:]))))
                elif q == "forall" and _head(c) == "exists":  # (=> (exists (ys) B) P) is (=> B P) at every ys
                    lifted = self.p.subst(c, {})
                    types.update((b.items[0].text, b.items[1]) for b in lifted.items[1].items)
                    todo[:0] = _conjuncts(lifted.items[2])
                else:
                    out.append(c)
                    continue
                changed = True
            g = None
            for c in reversed(out):
                g = c if g is None else self.p.copy(Form((Sym("and"), c, g), c.pos), c)  # where it's reported
            new = None if not changed else g if q == "exists" else self.p.copy(Form((Sym("=>"), g, body.items[2]), body.pos), body)
            self.p.rewrites[id(x), unknown] = new and (list(types), types, out, new)
        r = self.p.rewrites[id(x), unknown]
        if r is None:
            return UNKNOWN
        names, types, out, new = r
        seen = [False, False, False]
        self.points(q == "exists", names, *_kinds(names, types), out, new, dict(env), 0, seen, True)
        return q == "exists" if seen[0] else UNKNOWN if seen[1] else q == "forall"

    def split(self, names, ints, bools, seqs, body, env):
        """D125's rule 2: (forall (xs) (== A B)), when every conjunct of A and B can't fail, as
        (forall (xs) (=> A B)) and (forall (xs) (=> B A)), each evaluated whatever the other gives."""
        a, b = body.items[1], body.items[2]
        if not all(self.cant_fail(c, names, ints, env) for c in _conjuncts(a) + _conjuncts(b)):
            return UNKNOWN
        if ("split", id(body)) not in self.p.rewrites:  # each half is reported at the equivalence
            self.p.rewrites["split", id(body)] = [self.p.copy(Form((Sym("=>"), p, c), body.pos), body) for p, c in ((a, b), (b, a))]
        seen = [False, False, False]
        for half in self.p.rewrites["split", id(body)]:
            self.points(False, names, ints, bools, seqs, _conjuncts(half.items[1]), half, dict(env), 0, seen)
        return False if seen[0] else UNKNOWN if seen[1] else True

    def cant_fail(self, c, free, ints, env):
        """Whether conjunct c can't fail, with the binders free unassigned (D58, D102): a comparison
        of binders and defined terms that mention none, a binder's membership in a finite collection
        such a term gives, or a term that mentions none and is a defined boolean."""
        op = _head(c)
        if op == "contains" and isinstance(c.items[2], Sym) and c.items[2].text in free:
            return not _mentions(c.items[1], free) and isinstance(self.quiet(c.items[1], env), (tuple, frozenset, Map))
        if op in _FLIP and len(c.items) == 3:
            return all(isinstance(s, Sym) and s.text in free or not _mentions(s, free) and self.quiet(s, env) is not None
                       for s in c.items[1:])
        return not _mentions(c, free) and type(self.quiet(c, env)) is bool

    def witness(self, x, env):
        """D125's rule 3, in the workbench only: true at the first of SEARCH candidates for an ∃'s one
        binder of type int, bool or a sequence of either at which its body is true, else unknown. Its
        clause's definedness goals are proved, so the points it skips are defined."""
        binders, body = x.items[1].items, x.items[2]
        if len(binders) != 1:
            return UNKNOWN
        name, t = binders[0].items[0].text, _print(binders[0].items[1])
        ints = set()
        for n in {s.text for s in _nodes(body) if isinstance(s, Sym)} - {name}:
            if n in env:
                _ints(env[n], ints)
        atoms = {"int": sorted(ints | {0}), "bool": [False, True]}
        if t in atoms:
            candidates = atoms[t]
        elif t in ("(seq int)", "(seq bool)"):
            candidates = (tuple(c) for n in itertools.count() for c in itertools.product(atoms[t[5:-1]], repeat=n))
        else:
            return UNKNOWN
        inner = dict(env)
        for c in itertools.islice(candidates, self.search):
            inner[name] = c
            if self.eval(body, inner, True) is True:
                return True
        return UNKNOWN

    def span(self, x, free, ints, guard, env, seqs=()):
        """The values the guard allows binder x, with the binders before it fixed in env: a
        range or list, or None if it has no finite bounds (D58, D102). A sequence of int or bool
        that those leave with no finite range is read again, in a run of its own, by D126."""
        values = self.read(x, free, ints, guard, env)
        if values is not None or x not in seqs:
            return values
        own = _Run(self.p, self.check, FUEL, self.depth)
        own.soft = True
        return own.read(x, free, ints, guard, env, seqs[x])

    def read(self, x, free, ints, guard, env, elem=None):
        """span's reading. Bounds come only from the guard's leading conjuncts that can't fail, so
        a point they exclude makes the guard false at a conjunct whose evaluation can't fail, and
        skipping it hides nothing. An int binder is bounded by comparisons, and a binder of any type
        but bool by membership in a finite collection (D102). Given x's element type elem, x is a
        sequence no membership bounds, bounded by its length and the foralls over its positions,
        and searched (D126)."""
        lo = {n: None for n in free if n in ints}
        hi = dict(lo)
        steps = []  # (a, b, gap): a + gap <= b, between binders not yet fixed
        among = None  # the members x may take, in order
        lens, alls, elems = ({x: 0}, {x: None}), [], ({x: None}, {x: None})  # D126's
        for c in guard:
            op = _head(c)
            if elem is not None:
                if op == "contains" and c.items[2] == Sym(x):
                    return None  # D102's binder, not D126's
                n = self.length(c, x, free, env)
                if n is not None:
                    _bound(*lens, x, *n)
                    continue
                n = self.positions(c, x, free, env)
                if n is not None:
                    alls.append(c)
                    for o, v in n:
                        _bound(*elems, x, o, v)
                    continue
            if op == "contains" and isinstance(c.items[2], Sym) and c.items[2].text in free:
                s = None if _mentions(c.items[1], free) else self.quiet(c.items[1], env)
                if not isinstance(s, (tuple, frozenset, Map)):
                    break  # it might fail, or test membership in a set kept as its predicate, which might
                if not s:
                    return range(0)  # no member, so the guard holds nowhere
                z = c.items[2].text
                if z in lo:  # an int binder's members bound it, and so the binders it's compared with
                    _tighten(lo, z, min(s), max)
                    _tighten(hi, z, max(s), min)
                if z == x:  # a sequence's members in order, which may repeat a point; a set's in value order
                    s = s if isinstance(s, tuple) else sorted(s, key=_key)
                    among = [v for v in s if among is None or v in among]
                    if not among:
                        return range(0)
                continue
            if op not in _FLIP or len(c.items) != 3:  # not a comparison
                v = None if _mentions(c, free) else self.quiet(c, env)
                if v is False:
                    return range(0)  # false wherever it's reached: the guard holds nowhere
                if v is not True:
                    break  # it might fail at some point, so later conjuncts can't bound
                continue
            sides = []  # a binder not yet fixed, by name, or a value; values are never strings
            for s in c.items[1:]:
                if isinstance(s, Sym) and s.text in free:
                    sides.append(s.text)
                    continue
                v = None if _mentions(s, free) else self.quiet(s, env)
                if v is None:
                    break
                sides.append(v)
            if len(sides) < 2:
                break  # a side that might fail, or that uses a binder in a way that bounds nothing
            a, b = sides
            if not isinstance(a, str) and not isinstance(b, str):
                if not _COMPARE[op](a, b):
                    return range(0)
                continue
            if isinstance(b, str) and not isinstance(a, str):
                a, b, op = b, a, _FLIP[op]  # read E op x as x op' E
            if op == "!=" or a not in ints:
                continue  # can't fail, but bounds nothing
            if isinstance(b, str):
                if b in ints:
                    steps += _steps(a, op, b)
            elif type(b) is int:
                _bound(lo, hi, a, op, b)
            if not _settle(lo, hi, steps):
                return range(0)  # no point passes the conjuncts so far, so later ones never run
        if not _settle(lo, hi, steps):
            return range(0)
        if among is not None:
            return [v for v in among if x not in lo or ((lo[x] is None or lo[x] <= v) and (hi[x] is None or v <= hi[x]))]
        if elem is not None:
            if lens[1][x] is not None and lens[0][x] > lens[1][x]:
                return range(0)  # no length passes, so the guard holds nowhere
            if elem == "bool":
                return self.sequences(x, (False, True), lens, alls, env)
            if None in (elems[0][x], elems[1][x]):
                return None
            return self.sequences(x, range(elems[0][x], elems[1][x] + 1), lens, alls, env)
        if x not in lo or lo[x] is None or hi[x] is None:
            return None
        return range(lo[x], hi[x] + 1)

    def length(self, c, x, free, env):
        """D126: conjunct c as a bound on x's length, (op, v) for (len x) op E, with E an integer
        that mentions no binder in free and is defined here, of value v; else None."""
        n = Form((Sym("len"), Sym(x)))
        if _head(c) not in _FLIP or len(c.items) != 3 or n not in c.items[1:]:
            return None
        (a, b), op = c.items[1:], _head(c)
        if b == n:
            a, b, op = b, a, _FLIP[op]
        v = None if _mentions(b, free) else self.quiet(b, env)
        return (op, v) if type(v) is int else None

    def positions(self, c, x, free, env):
        """D126: conjunct c as a forall over x's positions, (forall (js) (=> G B)), which can't fail
        and is false at every sequence extending one where it's false; else None. G compares js,
        integers defined here and (len x), less a literal, as an inequality's greater side, so it gives
        each of js a finite range at every length, and B compares sums and differences of reads of x
        at j or j + a literal that G keeps in range, js and values defined here. Returns the bounds B
        puts on every element, [(op, v)] for (idx x i) op v, where G gives its one binder i 0 to
        (len x) - 1."""
        if _head(c) != "forall" or _head(c.items[2]) != "=>" or any(_print(d.items[1]) != "int" for d in c.items[1].items):
            return None
        js, (when, then) = [d.items[0].text for d in c.items[1].items], c.items[2].items[1:]
        hide = set(js) | set(free)
        lo, hi, top, steps = dict.fromkeys(js), dict.fromkeys(js), dict.fromkeys(js), []  # top[j]: j <= (len x) + top[j]
        narrow = False  # whether a conjunct of G may hold at fewer points than its bounds give

        def value(s):  # a value defined here that mentions neither js nor a binder in free
            return None if _mentions(s, hide) else self.quiet(s, env)

        for e in _conjuncts(when):
            if _head(e) not in _FLIP or len(e.items) != 3:
                return None
            sides = []
            for s in e.items[1:]:
                n = _less(s, x)
                sides.append(("j", s.text) if isinstance(s, Sym) and s.text in js else ("len", -n) if n is not None
                             else ("v", value(s)))
                if sides[-1][0] == "v" and type(sides[-1][1]) is not int:
                    return None
            ((ka, a), (kb, b)), op = sides, _head(e)
            if ka == "len" or ka == "v" and kb == "j":
                ka, a, kb, b, op = kb, b, ka, a, _FLIP[op]
            if ka == "len" or kb == "len" and op not in ("<", "<="):
                return None  # (len x) only as an inequality's greater side
            if op == "!=" or ka != "j":
                narrow = True
                continue
            if kb == "len":
                _tighten(top, a, b - (op == "<"), min)
            elif kb == "j":
                steps += _steps(a, op, b)
                narrow = True
            else:
                _bound(lo, hi, a, op, b)
        _settle(lo, hi, steps)
        _settle(dict.fromkeys(js), top, steps)
        if any(lo[j] is None or hi[j] is None and top[j] is None for j in js):
            return None  # D58 reads no finite range for j at some length

        def term(s):  # a sum or difference of reads of x that G keeps in range, js, and values defined here
            if _head(s) in ("+", "-") and len(s.items) == 3:
                return term(s.items[1]) and term(s.items[2])
            if _head(s) == "idx" and s.items[1] == Sym(x):
                j, d = s.items[2], Int(0)
                if _head(j) == "+" and len(j.items) == 3:
                    j, d = j.items[1:]
                return (isinstance(j, Sym) and j.text in js and isinstance(d, Int) and lo[j.text] + d.value >= 0
                        and top[j.text] is not None and top[j.text] + d.value <= -1)
            return isinstance(s, Sym) and s.text in js or value(s) is not None

        whole = len(js) == 1 and not narrow and lo[js[0]] == 0 and hi[js[0]] is None and top[js[0]] == -1
        read = Form((Sym("idx"), Sym(x), Sym(js[0])))
        elems = []
        for e in _conjuncts(then):
            if _head(e) not in _FLIP or len(e.items) != 3 or not (term(e.items[1]) and term(e.items[2])):
                return None
            (a, b), op = e.items[1:], _head(e)
            if b == read:
                a, b, op = b, a, _FLIP[op]
            if whole and a == read and type(v := value(b)) is int:
                elems.append((op, v))
        return elems

    def sequences(self, x, elems, lens, alls, env):
        """D126's search, in this run of its own: x's points, breadth first from the empty sequence,
        each length's survivors extended by each element in order. A sequence survives where every
        forall over x's positions in alls is true, and a sequence extending one where it's false is
        never built. None where one is neither true nor false, or the fuel runs out."""
        if lens[1][x] is None and not alls and elems:
            return None  # every sequence survives at every length, so the fuel would run out
        level, out, n = [()], [], 0
        self.fuel -= 1
        while True:
            keep = []
            for s in level:
                inner = {**env, x: s}
                for c in alls:
                    v = self.quiet(c, inner)
                    if type(v) is not bool:
                        return None
                    if not v:
                        break
                else:
                    keep.append(s)
            if n >= lens[0][x]:
                out += keep
            if not keep or lens[1][x] is not None and n >= lens[1][x]:
                return out
            level = []
            for s in keep:
                for v in elems:
                    self.fuel -= 1
                    if self.fuel < 0:
                        return None
                    level.append(s + (v,))
            n += 1

    # B17-1's expressions (docs/b17-1.md §7, §8).

    def construct(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else Data(x.items[0].text, tuple(v))

    def e_match(self, x, env, g):
        v = self.eval(x.items[1], env, g)
        return UNKNOWN if v is UNKNOWN else self.eval(self.arm(x, v, env), env, g)

    def e_is(self, x, env, g):
        v = self.eval(x.items[2], env, g)
        return UNKNOWN if v is UNKNOWN else v.ctor == x.items[1].text

    def e_field(self, x, env, g):
        v = self.eval(x.items[1], env, g)
        return UNKNOWN if v is UNKNOWN else v.fields[self.slot(v, x, g)]

    def e_tuple(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else Tup(tuple(v))

    def e_get(self, x, env, g):
        v = self.eval(x.items[1], env, g)
        return UNKNOWN if v is UNKNOWN else v.items[x.items[2].value]

    def e_rank(self, x, env, g):
        v = self.eval(x.items[1], env, g)
        return UNKNOWN if v is UNKNOWN else _rank(v)

    def e_iset_lit(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else frozenset(v)

    def e_iset_of(self, x, env, g):
        """A set kept as its predicate. Testing a member runs inside the calls and the clause
        that built it, so a recursive call and a failure there are seen as theirs (D57)."""
        name, body, snap = x.items[1].items[0].items[0].text, x.items[2], dict(env)
        frames, active, clause = self.frames[:], set(self.active), self.clause

        def test(y):
            saved, k = (self.frames, self.active, self.clause), 0
            while k < min(len(frames), len(saved[0])) and frames[k] is saved[0][k]:
                k += 1  # the calls both stacks share, which count once
            self.frames, self.active, self.clause = saved[0] + frames[k:], saved[1] | active, clause
            try:
                return self.eval(body, {**snap, name: y}, True)
            finally:
                self.frames, self.active, self.clause = saved
        return Pred(test, self)

    def e_map_lit(self, x, env, g):
        v = [(self.eval(c.items[0], env, g), self.eval(c.items[1], env, g)) for c in x.items[1:]]
        return UNKNOWN if any(a is UNKNOWN or b is UNKNOWN for a, b in v) else Map(v)  # a later key wins

    def e_sets(self, x, env, g):
        """union, diff and inter of sets, and union of maps, where the right one's values win."""
        v = self.operands(x, env, g)
        if v is None:
            return UNKNOWN
        (a, b), h = v, x.items[0].text
        if isinstance(a, Map):
            return Map({**a, **b})
        if isinstance(a, frozenset) and isinstance(b, frozenset):
            return a | b if h == "union" else a - b if h == "diff" else a & b
        if h == "union":
            return Pred(lambda y: _not(_and(_not(self.member(a, y)), _not(self.member(b, y)))), self)
        if h == "diff":
            return Pred(lambda y: _and(self.member(a, y), _not(self.member(b, y))), self)
        return Pred(lambda y: _and(self.member(a, y), self.member(b, y)), self)

    def e_update(self, x, env, g):
        v = self.operands(x, env, g)
        return UNKNOWN if v is None else Map({**v[0], v[1]: v[2]})

    def e_lookup(self, x, env, g):
        v = self.operands(x, env, g)
        if v is None:
            return UNKNOWN
        m, k = v
        if k not in m:
            self.fail("BOUNDS", x, f"(lookup m {_term(k)}) of a map without that key", g)
        self.saw("BOUNDS", x)
        return m[k]

    def apply(self, x, env, g=True):
        """A ghost-fn call: its requires, its measure if recursive, then its body, memoized (D57)."""
        name = x.items[0].text
        fn = self.p.fns.get(name)
        if fn is None:
            raise _Unbound(name, self.p.node(x), "isn't defined; the program doesn't pass tier 0")
        args = tuple([self.eval(a, env, True) for a in x.items[1:]])
        if any(a is UNKNOWN for a in args):
            return UNKNOWN
        fenv, key = dict(zip(fn.params, args)), (fn.name, args)
        try:
            hash(key)
        except _Undecided:  # an argument holds a set kept as its predicate: key it by identity
            key = (fn.name, _ident(args))
        caller = self.frames[-1] if self.frames else None
        if key in self.active:  # g(A) needs g(A) again, so the recursion can't descend
            m = self.quiet(fn.decreases, fenv) if fn.decreases is not None else None
            if m is not None:
                self.term(fn, m, m, x)  # fails, since m < m doesn't hold
            clause = fn.decreases if fn.decreases is not None else fn.item
            self.saw("TERM", x, held=False)
            raise _Stop(Contract("TERM", self.p.node(clause), self.p.node(x),
                                 "a recursive call with its caller's own arguments"))
        if key in self.memo:  # its requires held before; a recursive call still checks its measure
            self.saw("PRE", x)
            if self.check and fn.decreases is not None and caller is not None and caller[0] is fn:
                m = self.ghost(fn.decreases, fenv)
                if m is UNKNOWN:
                    self.note("TERM", fn.decreases, x)
                else:
                    self.term(fn, m, self.old(caller), x)
            return self.memo[key]
        depth = len(self.frames)
        self.active.add(key)
        try:
            if not self.enter(fn, fenv, x):
                return UNKNOWN
            v = self.ghost(fn.body, fenv)
        finally:
            del self.frames[depth:]
            self.active.discard(key)
        self.memo[key] = v
        return v


_BINARY = {"+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "and", "or", "=>"}
_EXPRS = {
    "not": _Run.e_not, "neg": _Run.e_neg, "if": _Run.e_if, "len": _Run.e_len, "idx": _Run.e_idx,
    "borrow": _Run.e_borrow, "vec-new": _Run.e_vec_new, "seq-build": _Run.e_seq_build,
    "seq-lit": _Run.e_seq_lit, "take": _Run.e_take, "drop": _Run.e_take, "concat": _Run.e_concat,
    "last": _Run.e_last, "contains": _Run.e_contains, "multiset": _Run.e_multiset,
    "msum": _Run.e_msum, "occurrences": _Run.e_occurrences,
    "forall": _Run.e_quantifier, "exists": _Run.e_quantifier,
}
_EXPRS_1 = {
    "match": _Run.e_match, "is": _Run.e_is, "field": _Run.e_field, "tuple": _Run.e_tuple, "get": _Run.e_get,
    "rank": _Run.e_rank, "iset-lit": _Run.e_iset_lit, "iset-of": _Run.e_iset_of, "map-lit": _Run.e_map_lit,
    "union": _Run.e_sets, "diff": _Run.e_sets, "inter": _Run.e_sets, "update": _Run.e_update,
    "lookup": _Run.e_lookup,
}
_FLIP = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}
_COMPARE = {"<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge, "==": operator.eq,
            "!=": operator.ne}


# L1's property tests (D80, D88, docs/b17-1.md §10).

_U64 = 2**64 - 1
_BOUNDARY = (MIN, MIN + 1, -1, 0, 1, MAX - 1, MAX)


def _ground(t, env):
    """Type form t with env's type parameters replaced, as nested tuples: ("vec", ("i64",))."""
    if isinstance(t, Sym):
        return env.get(t.text, (t.text,))
    if t.items[0].text == "ref":  # (ref (slice T)), a spec's parameter
        return _ground(t.items[1], env)
    return (t.items[0].text, *[_ground(a, env) for a in t.items[1:]])


class _Draws:
    """D88's inputs: one SplitMix64 stream, consumed in §10's order. A def's parameters are
    runtime types (§3), so these are the only types a value is drawn for."""

    def __init__(self, program, seed, narrow=True):
        self.p, self.state, self.narrow = program, seed, narrow

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & _U64
        z = ((self.state ^ (self.state >> 30)) * 0xBF58476D1CE4E5B9) & _U64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & _U64
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def args(self, names, types, requires):
        """One draw of a def's parameters, in order (§10), or None when it's dropped. In B17-1, an i64
        parameter is drawn within the range that the requires' leading conjuncts that can't fail give
        it, with the parameters drawn so far fixed and the rest unassigned, as D58 reads a guard. An
        empty range drops the draw at once (D125)."""
        guard, env, ints = [c for e in requires for c in _conjuncts(e)], {}, {n for n, t in zip(names, types) if t == ("i64",)}
        self.spans = {}  # each i64 parameter's range, as the requires narrowed it, for D128's check 4
        for k, (n, t) in enumerate(zip(names, types)):
            values = None
            if self.narrow and self.p.sub and t == ("i64",):
                r = _Run(self.p, True, FUEL, DEPTH)
                r.soft = True  # its own fuel, whose running out only ends the conjuncts read
                values = r.span(n, names[k:], ints, guard, env)
            if values is None:
                env[n] = self.value(t)
                continue
            lo, hi = (values.start, values.stop - 1) if isinstance(values, range) else (min(values, default=1), max(values, default=0))
            lo, hi = max(lo, MIN), min(hi, MAX)
            self.spans[n] = lo, hi
            if lo > hi:
                return None
            env[n] = lo + self.next() % (hi - lo + 1)
        return tuple(env[n] for n in names)

    def ctors(self, t):
        """Data type t's constructors, each as (name, its field types)."""
        item = self.p.datas[t[0]]
        env = {a.text: u for a, u in zip(item.items[2].items, t[1:])}
        return [(c.items[0].text, [_ground(f.items[1], env) for f in c.items[1:]]) for c in item.items[3:]]

    def value(self, t, depth=0):
        h = t[0]
        if h == "bool":
            return self.below(2) == 1
        if h == "i64":
            k = self.below(4)
            if k < 2:
                return self.below(21) - 10
            if k == 2:
                return _BOUNDARY[self.below(7)]
            v = self.next()
            return v - 2**64 if v > MAX else v
        if h in ("vec", "slice"):
            return tuple([self.value(t[1], depth) for _ in range(self.below(9))])
        if h == "tuple":
            return Tup(tuple([self.value(u, depth) for u in t[1:]]))
        if depth == 4:
            return self.smallest(t)[1]
        ctors = self.ctors(t)
        name, fields = ctors[self.below(len(ctors))]
        return Data(name, tuple([self.value(f, depth + 1) for f in fields]))

    def smallest(self, t, seen=()):
        """How many constructors t's smallest value is built with, and the value, or None for a
        data type already being built: a smallest value never holds its own type."""
        h = t[0]
        if h in ("bool", "i64", "vec", "slice"):
            return 0, {"bool": False, "i64": 0}.get(h, ())
        if h == "tuple":
            parts = [self.smallest(u, seen) for u in t[1:]]
            return None if None in parts else (sum(p[0] for p in parts), Tup(tuple(p[1] for p in parts)))
        if t in seen:
            return None
        best = None
        for name, fields in self.ctors(t):  # the first in declaration order among ties
            parts = [self.smallest(f, seen + (t,)) for f in fields]
            if None not in parts and (best is None or 1 + sum(p[0] for p in parts) < best[0]):
                best = 1 + sum(p[0] for p in parts), Data(name, tuple(p[1] for p in parts))
        return best


def test_def(module, name, seed, subset=SUBSET, fuel=FUEL, kept=KEPT, draws=DRAWS):
    """Run the def name, checking on, on inputs from a stream starting at seed: the inputs kept,
    how many of them evaluated each goal, and for each goal one refuted, its input and outcome. An input is dropped if its requires fail or are unknown, or its run ends in a limit,
    so it tests nothing, or if the run reaches a spec with no def."""
    p = _Program(module, subset)
    fn, gen = p.fns[name], _Draws(p, seed)
    types, top = [_ground(t, {}) for t in fn.types], p.node(fn.item)
    inputs, counts, refuted = [], Counter(), {}
    with _deep(DEPTH):
        for _ in range(draws):
            if len(inputs) == kept:
                break
            args = gen.args(fn.params, types, fn.requires)
            if args is None:
                continue
            r = _Run(p, True, fuel, DEPTH)
            r.seen = {}
            try:
                out = Ok(r.invoke(fn, args, fn.item))
            except _Stop as e:
                out = e.outcome
            except _Unbound:
                continue
            if (isinstance(out, Limit) or (isinstance(out, Contract) and out.kind == "PRE" and out.node == top)
                    or any(u.kind == "PRE" and u.node == top for u in r.unchecked)):
                continue
            inputs.append(args)
            for k, held in r.seen.items():
                counts[k] += 1
                if not held:
                    refuted.setdefault(k, (" ".join(map(_term, args)), text_of(out)))
    return inputs, counts, refuted


# WP4b's witnesses (D121): a spec's clauses at concrete values, whether or not it has a def.

def _spec(module, name):
    return next(it for it in module.items[3:] if it.items[0].text == "spec" and it.items[1].text == name)


def _holds(p, spec, args, results, fuel=FUEL, search=()):
    """Spec's requires at args in order, stopping at the first that doesn't hold, since a later
    one may assume it; then, given results, its ensures. Each is (kind, clause, value), the value
    None where the clause is undefined or unknown (D57, D58)."""
    env = dict(zip(_names(_clauses(spec, "params")), args))
    env.update(zip(_names(_clauses(spec, "returns")), results or ()))
    r, out = _Run(p, True, fuel, DEPTH), []
    for kind in ("requires", "ensures") if results is not None else ("requires",):
        for e in _clauses(spec, kind):
            r.search = SEARCH if id(e) in search else 0
            if r.search or search:
                r.memo = {}  # a value found by searching isn't one a run would find, nor the other way round
            try:
                v = r.quiet(e, env)
            except _Stop:  # a limit
                v = None
            out.append((kind, e, v))
            if kind == "requires" and v is not True:
                return out
    return out


def holds(module, name, args, results=None, subset=SUBSET, fuel=FUEL):
    """Spec name's clauses at args, and at results if given, as _holds gives them, in fuel steps."""
    with _deep(DEPTH):
        return _holds(_Program(module, subset), _spec(module, name), tuple(_value(a) for a in args), results, fuel)


class _OutOfCPU(BaseException):
    pass


def verdicts(module, name, args, results=None, subset=SUBSET, fuel=FUEL):
    """Spec name's clauses as holds gives them, but each evaluated alone, in fuel steps and CPU seconds of its own,
    whether or not the requires before it hold, and with why one has no value: "undefined" where it calls a ghost-fn outside its requires, or
    applies an operation outside its domain, and "undecided" where it's unknown or runs out (D128's check 4). The CPU
    bound is for big integers, whose size steps don't count: DH0108's memoized factorials of a drawn n near 10^6
    fill memory well within its steps. Main thread only, for the signal."""
    p, spec, out = _Program(module, subset), _spec(module, name), []
    env = dict(zip(_names(_clauses(spec, "params")), map(_value, args)))
    env.update(zip(_names(_clauses(spec, "returns")), results or ()))
    def out_of_cpu(*_):
        raise _OutOfCPU
    old = signal.signal(signal.SIGVTALRM, out_of_cpu)
    try:
        with _deep(DEPTH):
            for kind in ("requires", "ensures") if results is not None else ("requires",):
                for e in _clauses(spec, kind):
                    signal.setitimer(signal.ITIMER_VIRTUAL, CPU)
                    try:
                        v = _Run(p, True, fuel, DEPTH).ghost(e, env)
                    except _Stop as stop:
                        v = "undecided" if isinstance(stop.outcome, Limit) else "undefined"
                    except _OutOfCPU:
                        v = UNKNOWN
                    finally:
                        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
                    out.append((kind, e, "undecided" if v is UNKNOWN else v))
    finally:
        signal.signal(signal.SIGVTALRM, old)
    return out


def spec_inputs(module, name, seed, k, subset=SUBSET, draws=DRAWS, search=()):
    """The first k of D88's inputs for spec name, from a stream starting at seed, whose requires all hold.
    The requires clauses in search may look for an ∃'s witness (D125's rule 3)."""
    p, spec, out = _Program(module, subset), _spec(module, name), []
    params = _clauses(spec, "params")
    gen, types = _Draws(p, seed), [_ground(t, {}) for t in _types(params)]
    with _deep(DEPTH):
        for _ in range(draws):
            if len(out) == k:
                break
            args = gen.args(_names(params), types, _clauses(spec, "requires"))
            if args is not None and all(v is True for _, _, v in _holds(p, spec, args, None, search=search)):
                out.append(args)
    return out


def _conjuncts(x):
    if _head(x) == "and":
        return _conjuncts(x.items[1]) + _conjuncts(x.items[2])
    return [x]


def _steps(x, op, y):
    """x op y between two binders, as (a, b, gap) meaning a + gap <= b."""
    return {"<": [(x, y, 1)], "<=": [(x, y, 0)], ">": [(y, x, 1)], ">=": [(y, x, 0)],
            "==": [(x, y, 0), (y, x, 0)]}[op]


def _tighten(bounds, x, v, pick):
    bounds[x] = v if bounds[x] is None else pick(bounds[x], v)


def _bound(lo, hi, x, op, v):
    """Tighten x's bounds by x op v, an integer, as D58 reads a comparison."""
    if op in ("<", "<=", "=="):
        _tighten(hi, x, v - 1 if op == "<" else v, min)
    if op in (">", ">=", "=="):
        _tighten(lo, x, v + 1 if op == ">" else v, max)


def _less(s, x):
    """n where s is (len x) less n, a non-negative literal, written (len x) or (- (len x) n); else None."""
    n = Form((Sym("len"), Sym(x)))
    if s == n:
        return 0
    if _head(s) == "-" and len(s.items) == 3 and s.items[1] == n and isinstance(s.items[2], Int) and s.items[2].value >= 0:
        return s.items[2].value
    return None


def _kinds(names, types):
    """A quantifier's int binders, its bool binders, and its sequences of int or bool with their element types."""
    kinds = {n: _print(types[n]) for n in names}
    return ({n for n in names if kinds[n] == "int"}, {n for n in names if kinds[n] == "bool"},
            {n: kinds[n][5:-1] for n in names if kinds[n] in ("(seq int)", "(seq bool)")})


def _nodes(x):
    yield x
    if isinstance(x, Form):
        for c in x.items:
            yield from _nodes(c)


def _ints(v, out):
    """Add the integers in value v to out (D125's rule 3)."""
    if type(v) is int:
        out.add(v)
    elif isinstance(v, (tuple, frozenset)):
        for x in v:
            _ints(x, out)
    elif isinstance(v, (Tup, Data)):
        _ints(v.parts(), out)
    elif isinstance(v, Map):
        _ints(tuple(v.items()), out)
    elif isinstance(v, Multiset):
        _ints(tuple(x for x, _ in v.counts), out)


def _mentions(x, names):
    if isinstance(x, Sym):
        return x.text in names
    return isinstance(x, Form) and any(_mentions(c, names) for c in x.items)


def _settle(lo, hi, steps):
    """Pass bounds along each a + gap <= b until none changes; False if some range is empty."""
    for _ in range(len(lo) + 1):
        changed = False
        for a, b, gap in steps:
            if hi[b] is not None and (hi[a] is None or hi[b] - gap < hi[a]):
                hi[a], changed = hi[b] - gap, True
            if lo[a] is not None and (lo[b] is None or lo[a] + gap > lo[b]):
                lo[b], changed = lo[a] + gap, True
        if not changed:
            break
    return all(lo[n] is None or hi[n] is None or lo[n] <= hi[n] for n in lo)


def main(argv):
    subset = SUBSET
    if argv[:1] == ["--subset"] and argv[1:2] in (["0"], ["1"]):
        subset, argv = int(argv[1]), argv[2:]
    check, fuel = False, FUEL
    while argv and argv[0] in ("--check", "--fuel"):
        if argv.pop(0) == "--check":
            check = True
        elif argv and argv[0].isdigit():
            fuel = int(argv.pop(0))
        else:
            argv = []
    if len(argv) < 2:
        print("usage: uv run --no-project b17c/interp.py [--subset 0|1] [--check] [--fuel N] FILE NAME ARG...",
              file=sys.stderr)
        return 2
    path, name, *exprs = argv
    try:
        module = parse(Path(path).read_bytes(), subset)
    except OSError as e:
        print(f"{path}: {e.strerror}", file=sys.stderr)
        return 2
    except ParseError as e:
        print(f"{path}:{e}", file=sys.stderr)
        return 2
    try:
        args = []
        for k, expr in enumerate(exprs, 1):
            try:
                args.append(value(module, expr, subset))
            except ParseError as e:
                raise ValueError(f"argument {k}:{e}") from None
        out = run(module, name, args, check=check, fuel=fuel, subset=subset)
    except ValueError as e:
        print(f"{path}: {e}", file=sys.stderr)
        return 2
    print(text_of(out))
    return 0 if isinstance(out, Ok) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
