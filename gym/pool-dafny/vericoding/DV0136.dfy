//== preamble
//== signature
method copy(src: vec<i64>, s_start: i64, dest: vec<i64>, d_start: i64, length: i64) returns (result: vec<i64>)
  requires s_start >= 0
  requires d_start >= 0
  requires length >= 0
  requires |src| >= s_start + length
  requires |dest| >= d_start + length
  ensures |result| == |dest|
  ensures forall i: int :: 0 <= i < d_start ==> result[i] == dest[i]
  ensures forall i: int :: d_start + length <= i < |result| ==> result[i] == dest[i]
  ensures forall i: int {:trigger result[d_start + i]} :: 0 <= i < length ==> result[d_start + i] == src[s_start + i]
//== solution
method copy(src: vec<i64>, s_start: i64, dest: vec<i64>, d_start: i64, length: i64) returns (result: vec<i64>)
  requires s_start >= 0
  requires d_start >= 0
  requires length >= 0
  requires |src| >= s_start + length
  requires |dest| >= d_start + length
  ensures |result| == |dest|
  ensures forall i: int :: 0 <= i < d_start ==> result[i] == dest[i]
  ensures forall i: int :: d_start + length <= i < |result| ==> result[i] == dest[i]
  ensures forall i: int {:trigger result[d_start + i]} :: 0 <= i < length ==> result[d_start + i] == src[s_start + i]
{
  result := dest[..d_start] + src[s_start..s_start + length] + dest[d_start + length..];
}
