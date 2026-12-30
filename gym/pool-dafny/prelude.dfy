// D128's prelude, before every Dafny task in gym/pool-dafny/: B17's runtime domains, its core
// library's ghost-fns and option type, and its division and remainder, which truncate (D37).

type i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
type vec<T> = s: seq<T> | |s| < 0x8000_0000_0000_0000

datatype option<T> = none | some(value: T)

ghost predicate in_i64(x: int)
{
  -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
}

ghost predicate sorted(s: seq<int>)
{
  forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
}

ghost function seq_update(s: seq<int>, i: int, e: int): seq<int>
  requires 0 <= i < |s|
{
  s[..i] + [e] + s[i + 1..]
}

function tdiv(a: int, b: int): int
  requires b != 0
{
  if a >= 0 then a / b else -((-a) / b)
}

function tmod(a: int, b: int): int
  requires b != 0
{
  a - b * tdiv(a, b)
}
