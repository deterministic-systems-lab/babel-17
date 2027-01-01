//== preamble
ghost function without(s: seq<int>, x: int): seq<int>
  decreases |s|
{
  if |s| == 0 then []
  else if s[|s| - 1] == x then without(s[..|s| - 1], x)
  else without(s[..|s| - 1], x) + [s[|s| - 1]]
}
//== signature
method remove_element(nums: vec<i64>, val: i64) returns (r: vec<i64>, i: i64)
  requires 0 <= |nums| && |nums| <= 100
  requires forall i: int :: 0 <= i && i < |nums| ==> 0 <= nums[i] && nums[i] <= 50
  requires 0 <= val && val <= 100
  ensures |r| == |nums|
  ensures forall j: int :: (0 < j && j < i) && i < |r| ==> r[j] != val
  ensures i == |without(nums, val)|
  ensures i <= |r|
  ensures multiset(r[..i]) == multiset(without(nums, val))
//== solution
method remove_element(nums: vec<i64>, val: i64) returns (r: vec<i64>, i: i64)
  requires 0 <= |nums| && |nums| <= 100
  requires forall i: int :: 0 <= i && i < |nums| ==> 0 <= nums[i] && nums[i] <= 50
  requires 0 <= val && val <= 100
  ensures |r| == |nums|
  ensures forall j: int :: (0 < j && j < i) && i < |r| ==> r[j] != val
  ensures i == |without(nums, val)|
  ensures i <= |r|
  ensures multiset(r[..i]) == multiset(without(nums, val))
{
  var v: seq<i64> := nums;
  var k := 0;
  var p := 0;
  while p < |v|
    invariant 0 <= k <= p <= |v|
    invariant |v| == |nums|
    invariant forall q: int :: 0 <= q < k ==> v[q] != val
    invariant forall q: int :: p <= q < |v| ==> v[q] == nums[q]
    invariant k == |without(nums[..p], val)|
    invariant multiset(v[..k]) == multiset(without(nums[..p], val))
  {
    assert nums[..p + 1][..p] == nums[..p];
    if v[p] != val {
      assert without(nums[..p + 1], val) == without(nums[..p], val) + [nums[p]];
      ghost var w0 := v[..k];
      v := v[k := v[p]];
      assert v[..k] == w0;
      assert v[..k + 1] == w0 + [nums[p]];
      k := k + 1;
    }
    p := p + 1;
  }
  assert nums[..p] == nums;
  r := v;
  i := k;
}
