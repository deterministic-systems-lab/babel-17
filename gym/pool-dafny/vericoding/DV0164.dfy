//== preamble
//== signature
method replace_greater(arr: vec<i64>, k: i64) returns (result: vec<i64>)
  ensures |result| == |arr|
  ensures forall i: int :: 0 <= i && i < |arr| ==> (arr[i] > k ==> result[i] == -1)
  ensures forall i: int :: 0 <= i && i < |arr| ==> (arr[i] <= k ==> result[i] == arr[i])
//== solution
method replace_greater(arr: vec<i64>, k: i64) returns (result: vec<i64>)
  ensures |result| == |arr|
  ensures forall i: int :: 0 <= i && i < |arr| ==> (arr[i] > k ==> result[i] == -1)
  ensures forall i: int :: 0 <= i && i < |arr| ==> (arr[i] <= k ==> result[i] == arr[i])
{
  result := seq(|arr|, i requires 0 <= i < |arr| => if arr[i] > k then -1 else arr[i]);
}
