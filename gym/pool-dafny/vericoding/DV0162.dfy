//== preamble
//== signature
method remove_front(a: vec<i64>) returns (result: vec<i64>)
  requires |a| > 0
  ensures |result| == |a| - 1
  ensures forall i: int :: 0 <= i < |result| ==> result[i] == a[i + 1]
//== solution
method remove_front(a: vec<i64>) returns (result: vec<i64>)
  requires |a| > 0
  ensures |result| == |a| - 1
  ensures forall i: int :: 0 <= i < |result| ==> result[i] == a[i + 1]
{
  result := a[1..];
}
