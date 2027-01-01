//== preamble
//== signature
method counting_bits(n: i64) returns (result: vec<i64>)
  requires 0 <= n
  requires n <= 960
  ensures |result| == n + 1
  ensures forall i: int :: 1 <= i && i < n + 1 ==> result[i] == result[i / 2] + i % 2
  ensures result[0] == 0
//== solution
method counting_bits(n: i64) returns (result: vec<i64>)
  requires 0 <= n
  requires n <= 960
  ensures |result| == n + 1
  ensures forall i: int :: 1 <= i && i < n + 1 ==> result[i] == result[i / 2] + i % 2
  ensures result[0] == 0
{
  var r: seq<i64> := [0];
  var i := 1;
  while i <= n
    invariant 1 <= i <= n + 1
    invariant |r| == i
    invariant r[0] == 0
    invariant forall j: int :: 0 <= j < i ==> 0 <= r[j] <= j
    invariant forall j: int :: 1 <= j < i ==> r[j] == r[j / 2] + j % 2
  {
    var x := r[i / 2] + i % 2;
    r := r + [x];
    i := i + 1;
  }
  result := r;
}
