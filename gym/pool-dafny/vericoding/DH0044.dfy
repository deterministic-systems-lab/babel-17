//== preamble
ghost predicate correct_output(l: seq<int>, result: seq<int>)
{
  |result| == |l| && (forall i: int :: (0 <= i && i < |l|) ==> result[i] == l[i] + 1)
}
//== signature
method incr_list(l: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |l|) ==> in_i64(l[i] + 1)
  ensures correct_output(l, result)
//== solution
method incr_list(l: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |l|) ==> in_i64(l[i] + 1)
  ensures correct_output(l, result)
{
  var r: seq<i64> := [];
  var i := 0;
  while i < |l|
    invariant 0 <= i <= |l|
    invariant |r| == i
    invariant forall j: int :: 0 <= j < i ==> r[j] == l[j] + 1
  {
    r := r + [l[i] + 1];
    i := i + 1;
  }
  result := r;
}
