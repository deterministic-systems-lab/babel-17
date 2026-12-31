//== preamble
ghost predicate valid_input(n: int, b: seq<int>)
{
  (n >= 2 && |b| == n - 1) && (forall i: int :: 0 <= i && i < |b| ==> b[i] >= 0)
}

ghost function min(a: int, b: int): int
{
  if a <= b then a else b
}

ghost function sum_mins(b: seq<int>, k: int): int
  requires 0 <= k
  requires k < |b|
  decreases k
{
  if k <= 0 then 0 else min(b[k - 1], b[k]) + sum_mins(b, k - 1)
}

ghost predicate correct_result(n: int, b: seq<int>, result: int)
  requires valid_input(n, b)
{
  if n == 2 then result == 2 * b[0] else result == (b[0] + b[n - 2]) + sum_mins(b, n - 2)
}
//== signature
method solve(b: vec<i64>, n: i64) returns (result: i64)
  requires n == |b| + 1
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |b| ==> b[i] >= 0
  requires forall k: int :: 0 <= k && k <= n - 2 ==> in_i64((b[0] + b[n - 2]) + sum_mins(b, k))
  ensures correct_result(n, b, result)
//== solution
method solve(b: vec<i64>, n: i64) returns (result: i64)
  requires n == |b| + 1
  requires n >= 2
  requires forall i: int :: 0 <= i && i < |b| ==> b[i] >= 0
  requires forall k: int :: 0 <= k && k <= n - 2 ==> in_i64((b[0] + b[n - 2]) + sum_mins(b, k))
  ensures correct_result(n, b, result)
{
  assert in_i64((b[0] + b[n - 2]) + sum_mins(b, 0));
  if n == 2 {
    return 2 * b[0];
  }
  var s := b[0] + b[n - 2];
  var k := 0;
  while k < n - 2
    invariant 0 <= k <= n - 2
    invariant s == (b[0] + b[n - 2]) + sum_mins(b, k)
    decreases n - 2 - k
  {
    s := s + (if b[k] <= b[k + 1] then b[k] else b[k + 1]);
    k := k + 1;
  }
  assert in_i64((b[0] + b[n - 2]) + sum_mins(b, k));
  return s;
}
