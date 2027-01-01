//== preamble
ghost function sum_seq(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum_seq(s[1..])
}
//== signature
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires |arr| == n
  requires n >= 1
  requires forall i: int :: 0 <= i < n ==> in_i64(arr[i] + sum_seq(arr[i + 1..]))
  ensures tmod(sum_seq(arr), n) == 0 ==> result == n
  ensures tmod(sum_seq(arr), n) != 0 ==> result == n - 1
  ensures result == n || result == n - 1
//== solution
method solve(arr: vec<i64>, n: i64) returns (result: i64)
  requires |arr| == n
  requires n >= 1
  requires forall i: int :: 0 <= i < n ==> in_i64(arr[i] + sum_seq(arr[i + 1..]))
  ensures tmod(sum_seq(arr), n) == 0 ==> result == n
  ensures tmod(sum_seq(arr), n) != 0 ==> result == n - 1
  ensures result == n || result == n - 1
{
  var total: int := 0;
  var i: int := n;
  while i > 0
    invariant 0 <= i <= n
    invariant total == sum_seq(arr[i..])
    decreases i
  {
    assert arr[i - 1..][1..] == arr[i..];
    total := arr[i - 1] + total;
    i := i - 1;
  }
  assert arr[0..] == arr;
  if tmod(total, n) == 0 {
    result := n;
  } else {
    result := n - 1;
  }
}
