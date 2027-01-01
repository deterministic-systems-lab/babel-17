//== preamble
ghost predicate valid_input(n: int, a: seq<int>)
{
  (n >= 1 && |a| == n) && (forall i: int :: 0 <= i && i < n ==> a[i] >= 0)
}

ghost function count_survivors_from(n: int, a: seq<int>, start: int, left: int): int
  requires valid_input(n, a)
  requires 0 <= start && start <= n
  requires left <= n
  decreases n - start
{
  if start >= n
  then 0
  else
    (if n - 1 - start < left then 1 else 0)
    + count_survivors_from(n, a, start + 1,
        if n - 1 - start - a[n - 1 - start] < left then n - 1 - start - a[n - 1 - start] else left)
}

ghost function count_survivors(n: int, a: seq<int>): int
  requires valid_input(n, a)
{
  count_survivors_from(n, a, 0, n)
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 0
  requires |a| == n
  requires n >= 1
  ensures result >= 0
  ensures result <= n
  ensures result == count_survivors(n, a)
//== solution
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 0
  requires |a| == n
  requires n >= 1
  ensures result >= 0
  ensures result <= n
  ensures result == count_survivors(n, a)
{
  var left: int := n;
  var count: int := 0;
  var k: int := 0;
  while k < n
    invariant 0 <= k <= n
    invariant left <= n
    invariant 0 <= count <= k
    invariant count + count_survivors_from(n, a, k, left) == count_survivors(n, a)
    decreases n - k
  {
    var i := n - 1 - k;
    var nl := if i - a[i] < left then i - a[i] else left;
    assert count_survivors_from(n, a, k, left) == (if i < left then 1 else 0) + count_survivors_from(n, a, k + 1, nl);
    if i < left {
      count := count + 1;
    }
    left := nl;
    k := k + 1;
  }
  result := count;
}
