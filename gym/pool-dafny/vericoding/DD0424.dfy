//== preamble
ghost predicate valid_permut(a: seq<int>, b: seq<int>)
  requires |a| == |b|
{
  multiset(a) == multiset(b)
}
//== signature
method swap(a: vec<i64>, i: i64, j: i64) returns (r: vec<i64>)
  requires 0 <= i && i < |a|
  requires 0 <= j && j < |a|
  ensures |r| == |a|
  ensures r == seq_update(seq_update(a, i, a[j]), j, a[i])
  ensures valid_permut(r, a)
//== solution
method swap(a: vec<i64>, i: i64, j: i64) returns (r: vec<i64>)
  requires 0 <= i && i < |a|
  requires 0 <= j && j < |a|
  ensures |r| == |a|
  ensures r == seq_update(seq_update(a, i, a[j]), j, a[i])
  ensures valid_permut(r, a)
{
  var t := a[i];
  var v := a[i := a[j]];
  r := v[j := t];
  assert v == seq_update(a, i, a[j]);
  assert r == seq_update(v, j, t);
}
