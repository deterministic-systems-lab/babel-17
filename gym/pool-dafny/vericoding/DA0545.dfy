//== preamble
ghost function transform_element(x: int): int
{
  if tmod(x, 2) == 0 then x - 1 else x
}

ghost predicate valid_transformation(input: seq<int>, output: seq<int>)
{
  |output| == |input|
  && (forall i: int :: (0 <= i && i < |input|) ==> output[i] == transform_element(input[i]))
}
//== signature
method solve(a: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |a|) ==> in_i64(transform_element(a[i]))
  ensures valid_transformation(a, result)
//== solution
method solve(a: vec<i64>) returns (result: vec<i64>)
  requires forall i: int :: (0 <= i && i < |a|) ==> in_i64(transform_element(a[i]))
  ensures valid_transformation(a, result)
{
  var out: seq<i64> := [];
  var i := 0;
  while i < |a|
    invariant 0 <= i <= |a|
    invariant |out| == i
    invariant forall j: int :: 0 <= j < i ==> out[j] == transform_element(a[j])
  {
    assert in_i64(transform_element(a[i]));
    var x: i64 := if tmod(a[i], 2) == 0 then a[i] - 1 else a[i];
    out := out + [x];
    i := i + 1;
  }
  result := out;
}
