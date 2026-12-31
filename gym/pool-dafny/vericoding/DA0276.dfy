//== preamble
ghost function sum(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum(s[1..])
}

ghost function count(s: seq<int>, val: int): int
  decreases |s|
{
  if |s| == 0 then 0 else (if s[0] == val then 1 else 0) + count(s[1..], val)
}

ghost predicate optimal_distribution(result: seq<int>, n: int, m: int)
  requires m > 0
{
  ((|result| == m && (forall i: int :: 0 <= i && i < |result| ==> result[i] > 0))
   && (sum(result) == n && (forall i: int :: 0 <= i && i < |result| ==> (result[i] == tdiv(n, m) || result[i] == tdiv(n, m) + 1))))
  && (count(result, tdiv(n, m)) == m - tmod(n, m) && count(result, tdiv(n, m) + 1) == tmod(n, m))
}
//== signature
method solve(n: i64, m: i64) returns (result: vec<i64>)
  requires n >= m
  requires m > 0
  requires m <= 998
  ensures optimal_distribution(result, n, m)
//== solution
lemma count_split(s: seq<int>, a: int, x: int, y: int, v: int)
  requires 0 <= a <= |s|
  requires forall k: int :: 0 <= k < |s| ==> s[k] == (if k < a then x else y)
  ensures count(s, v) == (if x == v then a else 0) + (if y == v then |s| - a else 0)
  decreases |s|
{
  if |s| > 0 {
    var t := s[1..];
    var b := if a > 0 then a - 1 else 0;
    assert forall k: int :: 0 <= k < |t| ==> t[k] == s[k + 1];
    count_split(t, b, x, y, v);
  }
}

lemma sum_split(s: seq<int>, a: int, x: int, y: int)
  requires 0 <= a <= |s|
  requires forall k: int :: 0 <= k < |s| ==> s[k] == (if k < a then x else y)
  ensures sum(s) == a * x + (|s| - a) * y
  decreases |s|
{
  if |s| > 0 {
    var t := s[1..];
    var b := if a > 0 then a - 1 else 0;
    assert forall k: int :: 0 <= k < |t| ==> t[k] == s[k + 1];
    sum_split(t, b, x, y);
    if a > 0 {
      assert a * x == x + b * x;
    } else {
      assert (|s| - a) * y == y + (|t| - b) * y;
    }
  }
}

lemma div_facts(n: int, m: int)
  requires n >= m > 0
  ensures n == m * (n / m) + n % m && 0 <= n % m < m
  ensures tdiv(n, m) == n / m && tmod(n, m) == n % m
  ensures n / m >= 1
  ensures n % m > 0 ==> n / m < n
  ensures (m - n % m) * (n / m) + (m - (m - n % m)) * (n / m + 1) == n
{
  var base, r := n / m, n % m;
  assert n == m * base + r;
  if base <= 0 {
    assert m * base <= 0;
  }
  assert m * base == base + (m - 1) * base;
  assert (m - 1) * base >= 0;
  assert (m - r) * base + r * (base + 1) == m * base + r;
}

method solve(n: i64, m: i64) returns (result: vec<i64>)
  requires n >= m
  requires m > 0
  requires m <= 998
  ensures optimal_distribution(result, n, m)
{
  div_facts(n, m);
  var base := n / m;
  var r := n % m;
  var out: seq<i64> := [];
  var i := 0;
  while i < m
    invariant 0 <= i <= m
    invariant |out| == i
    invariant forall k: int :: 0 <= k < i ==> out[k] == (if k < m - r then base else base + 1)
  {
    out := out + [if i < m - r then base else base + 1];
    i := i + 1;
  }
  count_split(out, m - r, base, base + 1, base);
  count_split(out, m - r, base, base + 1, base + 1);
  sum_split(out, m - r, base, base + 1);
  result := out;
}
