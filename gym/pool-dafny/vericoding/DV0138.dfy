//== preamble
//== signature
method double_array_elements(s: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: 0 <= i && i < |s| ==> in_i64(2 * s[i])
  ensures |result| == |s|
  ensures forall i: int :: 0 <= i && i < |s| ==> result[i] == 2 * s[i]
//== solution
method double_array_elements(s: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: 0 <= i && i < |s| ==> in_i64(2 * s[i])
  ensures |result| == |s|
  ensures forall i: int :: 0 <= i && i < |s| ==> result[i] == 2 * s[i]
{
  result := seq(|s|, i requires 0 <= i < |s| => 2 * s[i]);
}
