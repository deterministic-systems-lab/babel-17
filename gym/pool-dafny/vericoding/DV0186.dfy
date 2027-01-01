//== preamble
//== signature
method array_sum(a: vec<i64>, b: vec<i64>) returns (result: vec<i64>)
  requires |a| == |b|
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(a[i] + b[i])
  ensures |result| == |a|
  ensures forall i: int :: 0 <= i && i < |a| ==> result[i] == a[i] + b[i]
//== solution
method array_sum(a: vec<i64>, b: vec<i64>) returns (result: vec<i64>)
  requires |a| == |b|
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(a[i] + b[i])
  ensures |result| == |a|
  ensures forall i: int :: 0 <= i && i < |a| ==> result[i] == a[i] + b[i]
{
  result := seq(|a|, i requires 0 <= i < |a| => a[i] + b[i]);
}
