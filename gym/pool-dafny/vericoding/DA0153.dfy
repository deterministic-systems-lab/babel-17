//== preamble
ghost predicate valid_input(n: int, a: seq<int>)
{
  ((n >= 1 && n <= 90) && |a| == n)
  && ((forall i: int :: 0 <= i && i < n ==> 1 <= a[i] && a[i] <= 90)
  && (forall i: int :: 0 <= i && i < n - 1 ==> a[i] < a[i + 1]))
}

ghost function find_cutoff(a: seq<int>, index: int, cutoff: int): int
  requires 0 <= index && index <= |a|
  decreases |a| - index
{
  if index >= |a| then cutoff
  else if a[index] > cutoff then cutoff
  else find_cutoff(a, index + 1, a[index] + 15)
}

ghost function min(x: int, y: int): int
{
  if x <= y then x else y
}

ghost predicate valid_output(result: int, n: int, a: seq<int>)
{
  valid_input(n, a) ==> ((1 <= result && result <= 90) && result == min(90, find_cutoff(a, 0, 15)))
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires |a| == n
  requires n >= 1
  requires n <= 90
  requires forall i: int :: 0 <= i && i < n ==> 1 <= a[i] && a[i] <= 90
  requires forall i: int :: 0 <= i && i < n - 1 ==> a[i] < a[i + 1]
  ensures valid_output(result, n, a)
//== solution
method solve(a: vec<i64>, n: i64) returns (result: i64)
  requires |a| == n
  requires n >= 1
  requires n <= 90
  requires forall i: int :: 0 <= i && i < n ==> 1 <= a[i] && a[i] <= 90
  requires forall i: int :: 0 <= i && i < n - 1 ==> a[i] < a[i + 1]
  ensures valid_output(result, n, a)
{
  var i: int := 0;
  var cutoff: int := 15;
  while i < n && a[i] <= cutoff
    invariant 0 <= i && i <= n
    invariant 15 <= cutoff && cutoff <= 105
    invariant find_cutoff(a, i, cutoff) == find_cutoff(a, 0, 15)
    decreases n - i
  {
    cutoff := a[i] + 15;
    i := i + 1;
  }
  assert find_cutoff(a, i, cutoff) == cutoff;
  if cutoff < 90 {
    result := cutoff;
  } else {
    result := 90;
  }
}
