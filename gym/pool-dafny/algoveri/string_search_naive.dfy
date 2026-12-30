//== preamble
ghost predicate matches_at(haystack: seq<int>, needle: seq<int>, start_index: int)
{
  (0 <= start_index && start_index + |needle| <= |haystack|)
  && (forall i: int :: 0 <= i < |needle| ==> haystack[start_index + i] == needle[i])
}
//== signature
method naive_search(haystack: vec<i64>, needle: vec<i64>) returns (indices: vec<i64>)
  requires |haystack| < 1000000
  requires |needle| < 1000000
  ensures forall k: int :: 0 <= k < |indices| ==> indices[k] >= 0
  ensures forall i: int :: 0 <= i < |indices| ==> matches_at(haystack, needle, indices[i])
  ensures forall i: int :: (0 <= i && i <= |haystack| - |needle|) && matches_at(haystack, needle, i) ==> exists k: int :: (0 <= k && k < |indices|) && indices[k] == i
//== solution
method naive_search(haystack: vec<i64>, needle: vec<i64>) returns (indices: vec<i64>)
  requires |haystack| < 1000000
  requires |needle| < 1000000
  ensures forall k: int :: 0 <= k < |indices| ==> indices[k] >= 0
  ensures forall i: int :: 0 <= i < |indices| ==> matches_at(haystack, needle, indices[i])
  ensures forall i: int :: (0 <= i && i <= |haystack| - |needle|) && matches_at(haystack, needle, i) ==> exists k: int :: (0 <= k && k < |indices|) && indices[k] == i
{
  var n := |haystack|;
  var m := |needle|;
  indices := [];
  if m > n {
    return;
  }
  var i: int := 0;
  while i <= n - m
    invariant 0 <= i <= n - m + 1
    invariant |indices| <= i
    invariant forall k: int :: 0 <= k < |indices| ==> 0 <= indices[k] < i
    invariant forall k: int :: 0 <= k < |indices| ==> matches_at(haystack, needle, indices[k])
    invariant forall p: int :: 0 <= p < i && matches_at(haystack, needle, p) ==> p in indices
  {
    var j := 0;
    while j < m && haystack[i + j] == needle[j]
      invariant 0 <= j <= m
      invariant forall t: int :: 0 <= t < j ==> haystack[i + t] == needle[t]
    {
      j := j + 1;
    }
    if j == m {
      assert matches_at(haystack, needle, i);
      indices := indices + [i];
    } else {
      assert haystack[i + j] != needle[j];
      assert !matches_at(haystack, needle, i);
    }
    i := i + 1;
  }
}
