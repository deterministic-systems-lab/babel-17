//== preamble
ghost function next_greater(s: seq<int>, x: int, k: int): int
  requires k >= 0
  decreases |s| - k
{
  if k >= |s| then -1 else if s[k] > x then s[k] else next_greater(s, x, k + 1)
}
//== signature
method next_greater_element(nums1: vec<i64>, nums2: vec<i64>) returns (result: vec<i64>)
  requires forall i: int, j: int :: ((0 <= i < |nums1|) && (0 <= j < |nums1|)) && i != j ==> nums1[i] != nums1[j]
  requires forall i: int, j: int :: ((0 <= i < |nums2|) && (0 <= j < |nums2|)) && i != j ==> nums2[i] != nums2[j]
  requires forall i: int :: 0 <= i < |nums1| ==> nums1[i] in nums2
  ensures |result| == |nums1|
  ensures forall i: int, p: int :: (0 <= i < |nums1| && (0 <= p < |nums2| && nums2[p] == nums1[i])) ==> result[i] == next_greater(nums2, nums1[i], p + 1)
//== solution
method next_greater_element(nums1: vec<i64>, nums2: vec<i64>) returns (result: vec<i64>)
  requires forall i: int, j: int :: ((0 <= i < |nums1|) && (0 <= j < |nums1|)) && i != j ==> nums1[i] != nums1[j]
  requires forall i: int, j: int :: ((0 <= i < |nums2|) && (0 <= j < |nums2|)) && i != j ==> nums2[i] != nums2[j]
  requires forall i: int :: 0 <= i < |nums1| ==> nums1[i] in nums2
  ensures |result| == |nums1|
  ensures forall i: int, p: int :: (0 <= i < |nums1| && (0 <= p < |nums2| && nums2[p] == nums1[i])) ==> result[i] == next_greater(nums2, nums1[i], p + 1)
{
  var n1 := |nums1|;
  var n2 := |nums2|;
  var r: seq<i64> := [];
  var i := 0;
  while i < n1
    invariant 0 <= i <= n1
    invariant |r| == i
    invariant forall t: int, q: int :: (0 <= t < i && (0 <= q < n2 && nums2[q] == nums1[t])) ==> r[t] == next_greater(nums2, nums1[t], q + 1)
    decreases n1 - i
  {
    var x := nums1[i];
    assert x in nums2;
    var j := 0;
    while j < n2 && nums2[j] != x
      invariant 0 <= j <= n2
      invariant forall q: int :: 0 <= q < j ==> nums2[q] != x
      decreases n2 - j
    {
      j := j + 1;
    }
    assert j < n2;
    var k := j + 1;
    while k < n2 && nums2[k] <= x
      invariant j < k <= n2
      invariant next_greater(nums2, x, j + 1) == next_greater(nums2, x, k)
      decreases n2 - k
    {
      k := k + 1;
    }
    var v: i64 := -1;
    if k < n2 {
      v := nums2[k];
    }
    assert v == next_greater(nums2, x, j + 1);
    r := r + [v];
    i := i + 1;
  }
  result := r;
}
