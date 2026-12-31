//== preamble
ghost predicate is_permutation(s: seq<int>)
{
  (|s| >= 1 && (forall i: int :: (0 <= i && i < |s|) ==> (1 <= s[i] && s[i] <= |s|)))
  && (forall i: int, j: int :: ((0 <= i && i < j) && j < |s|) ==> s[i] != s[j])
}
//== signature
method semi_ordered_permutation(nums: vec<i64>) returns (result: i64)
  requires |nums| <= 4611686018427387904
  ensures result >= 0
  ensures is_permutation(nums) ==> (forall i: int, j: int :: (((0 <= i && i < |nums|) && (0 <= j && j < |nums|)) && (nums[i] == 1 && nums[j] == |nums|)) ==> result == (i + ((|nums| - 1) - j)) - (if i > j then 1 else 0))
//== solution
method semi_ordered_permutation(nums: vec<i64>) returns (result: i64)
  requires |nums| <= 4611686018427387904
  ensures result >= 0
  ensures is_permutation(nums) ==> (forall i: int, j: int :: (((0 <= i && i < |nums|) && (0 <= j && j < |nums|)) && (nums[i] == 1 && nums[j] == |nums|)) ==> result == (i + ((|nums| - 1) - j)) - (if i > j then 1 else 0))
{
  var n := |nums|;
  var p1 := -1;
  var pn := -1;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant -1 <= p1 < i
    invariant -1 <= pn < i
    invariant p1 >= 0 ==> nums[p1] == 1
    invariant pn >= 0 ==> nums[pn] == n
    invariant p1 < 0 ==> forall t: int :: 0 <= t < i ==> nums[t] != 1
    invariant pn < 0 ==> forall t: int :: 0 <= t < i ==> nums[t] != n
  {
    if nums[i] == 1 {
      p1 := i;
    }
    if nums[i] == n {
      pn := i;
    }
    i := i + 1;
  }
  if p1 < 0 || pn < 0 {
    return 0;
  }
  if is_permutation(nums) {
    forall i: int, j: int | ((0 <= i && i < |nums|) && (0 <= j && j < |nums|)) && (nums[i] == 1 && nums[j] == |nums|)
      ensures i == p1 && j == pn
    {
      if i != p1 {
        assert nums[i] == nums[p1];
        if i < p1 {
          assert nums[i] != nums[p1];
        } else {
          assert nums[p1] != nums[i];
        }
      }
      if j != pn {
        assert nums[j] == nums[pn];
        if j < pn {
          assert nums[j] != nums[pn];
        } else {
          assert nums[pn] != nums[j];
        }
      }
    }
  }
  if p1 > pn {
    result := p1 + (n - 1 - pn) - 1;
  } else {
    result := p1 + (n - 1 - pn);
  }
}
