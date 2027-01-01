//== preamble
ghost function sum_squares(p: int, a: seq<int>): int
  decreases |a|
{
  if |a| == 0 then 0 else (p - a[0]) * (p - a[0]) + sum_squares(p, a[1..])
}

ghost predicate is_optimal_cost(result: int, a: seq<int>)
{
  result >= 0 && ((exists p: int :: (-100 <= p && p <= 100) && result == sum_squares(p, a)) && (forall q: int :: (-100 <= q && q <= 100) ==> result <= sum_squares(q, a)))
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |a|) ==> (-100 <= a[i] && a[i] <= 100)
  requires 1 <= n && n <= 100
  requires |a| == n
  ensures is_optimal_cost(result, a)
//== solution
lemma sq_le(d: int)
  requires -200 <= d <= 200
  ensures 0 <= d * d <= 40000
{
  if d >= 0 {
    assert d * d <= 200 * d;
  } else {
    assert d * d <= -200 * d;
  }
}

// the port's second spec, cost
method cost(a: vec<i64>, p: i64) returns (c: i64)
  requires forall i: int :: (0 <= i && i < |a|) ==> (-100 <= a[i] && a[i] <= 100)
  requires |a| <= 100
  requires -100 <= p && p <= 100
  ensures c == sum_squares(p, a)
  ensures 0 <= c && c <= 4000000
{
  c := 0;
  var i := 0;
  assert a[0..] == a;
  while i < |a|
    invariant 0 <= i <= |a|
    invariant c + sum_squares(p, a[i..]) == sum_squares(p, a)
    invariant 0 <= c <= 40000 * i
    decreases |a| - i
  {
    var d := p - a[i];
    sq_le(d);
    assert a[i..][1..] == a[i + 1..];
    assert sum_squares(p, a[i..]) == d * d + sum_squares(p, a[i + 1..]);
    c := c + d * d;
    i := i + 1;
  }
  assert sum_squares(p, a[|a|..]) == 0;
}

method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |a|) ==> (-100 <= a[i] && a[i] <= 100)
  requires 1 <= n && n <= 100
  requires |a| == n
  ensures is_optimal_cost(result, a)
{
  var best := cost(a, -100);
  ghost var bp: int := -100;
  var p: i64 := -99;
  while p <= 100
    invariant -99 <= p <= 101
    invariant -100 <= bp < p
    invariant best == sum_squares(bp, a)
    invariant best >= 0
    invariant forall q: int :: (-100 <= q && q < p) ==> best <= sum_squares(q, a)
    decreases 101 - p
  {
    var c := cost(a, p);
    if c < best {
      best := c;
      bp := p;
    }
    p := p + 1;
  }
  assert (-100 <= bp && bp <= 100) && best == sum_squares(bp, a);
  result := best;
}
