//== preamble
ghost function sum_abs(arr: seq<int>, i: int): int
  requires 0 <= i && i <= |arr|
  decreases |arr| - i
{
  if i == |arr|
  then 0
  else (if arr[i] >= 0 then arr[i] else -arr[i]) + sum_abs(arr, i + 1)
}
//== signature
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires 0 <= n
  requires |arr| == n
  requires forall i: int :: 0 <= i < n ==> in_i64(sum_abs(arr, i))
  ensures result == sum_abs(arr, 0)
//== solution
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires 0 <= n
  requires |arr| == n
  requires forall i: int :: 0 <= i < n ==> in_i64(sum_abs(arr, i))
  ensures result == sum_abs(arr, 0)
{
  var r := 0;
  var i := |arr|;
  while i > 0
    invariant 0 <= i <= |arr|
    invariant r == sum_abs(arr, i)
    decreases i
  {
    var x := arr[i - 1];
    r := (if x >= 0 then x else -x) + r;
    i := i - 1;
  }
  if n > 0 {
    assert in_i64(sum_abs(arr, 0));
  }
  result := r;
}
