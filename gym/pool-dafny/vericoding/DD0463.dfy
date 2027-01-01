//== preamble
ghost predicate distinct(nums: seq<int>)
{
  forall i: int, j: int :: ((0 <= i && i < j) && j < |nums|) ==> nums[i] != nums[j]
}
//== signature
method contains_duplicate(nums: vec<i64>) returns (result: bool)
  requires 1 <= |nums| && |nums| <= 100000
  requires forall i: int :: 0 <= i && i < |nums| ==> -1000000000 <= nums[i] && nums[i] <= 1000000000
  ensures result == distinct(nums)
//== solution
method contains_duplicate(nums: vec<i64>) returns (result: bool)
  requires 1 <= |nums| && |nums| <= 100000
  requires forall i: int :: 0 <= i && i < |nums| ==> -1000000000 <= nums[i] && nums[i] <= 1000000000
  ensures result == distinct(nums)
{
  var i := 0;
  while i < |nums|
    invariant 0 <= i <= |nums|
    invariant forall p: int, q: int :: 0 <= p < q < i ==> nums[p] != nums[q]
  {
    var j := 0;
    while j < i
      invariant 0 <= j <= i
      invariant forall p: int :: 0 <= p < j ==> nums[p] != nums[i]
    {
      if nums[j] == nums[i] {
        return false;
      }
      j := j + 1;
    }
    i := i + 1;
  }
  return true;
}
