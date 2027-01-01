//== preamble
ghost function tri(n: int): int
  requires n >= 0
  decreases if n % 2 == 0 then 0 else n
{
  if n == 1 then 3
  else if n % 2 == 0 then 1 + n / 2
  else tri(n - 1) + tri(n - 2) + tri(n + 1)
}
//== signature
method tribonacci(n: i64) returns (result: vec<i64>)
  requires n >= 0
  requires n <= 1000
  requires forall k: int :: 0 <= k <= n ==> in_i64(tri(k))
  ensures |result| == n + 1
  ensures forall i: int :: 0 <= i <= n ==> result[i] == tri(i)
  ensures forall i: int :: 0 <= i < |result| ==> result[i] >= 0
//== solution
method tribonacci(n: i64) returns (result: vec<i64>)
  requires n >= 0
  requires n <= 1000
  requires forall k: int :: 0 <= k <= n ==> in_i64(tri(k))
  ensures |result| == n + 1
  ensures forall i: int :: 0 <= i <= n ==> result[i] == tri(i)
  ensures forall i: int :: 0 <= i < |result| ==> result[i] >= 0
{
  result := [];
  var i := 0;
  while i <= n
    invariant 0 <= i <= n + 1
    invariant |result| == i
    invariant forall j: int :: 0 <= j < i ==> result[j] == tri(j)
    invariant forall j: int :: 0 <= j < i ==> result[j] >= 0
    decreases n + 1 - i
  {
    assert in_i64(tri(i));
    var x: int;
    if i == 1 {
      x := 3;
    } else if i % 2 == 0 {
      x := 1 + i / 2;
    } else {
      assert tri(i + 1) == 1 + (i + 1) / 2;
      x := result[i - 1] + result[i - 2] + (1 + (i + 1) / 2);
    }
    assert x == tri(i);
    result := result + [x];
    i := i + 1;
  }
}
