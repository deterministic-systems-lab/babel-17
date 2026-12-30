//== preamble
ghost function total_loot(houses: seq<int>, nums: seq<int>): int
  decreases |houses|
{
  if |houses| == 0 then
    0
  else
    (if 0 <= houses[0] < |nums| then nums[houses[0]] else 0) + total_loot(houses[1..], nums)
}

ghost predicate is_valid_robbery(houses: seq<int>, nums: seq<int>)
{
  (forall i: int :: 0 <= i < |houses| ==> 0 <= houses[i] < |nums|)
  && (forall i: int :: 0 <= i < |houses| - 1 ==> houses[i + 1] >= houses[i] + 2)
}
//== signature
method rob(nums: vec<i64>) returns (max_amount: i64)
  requires |nums| <= 100
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] <= 10000
  ensures max_amount >= 0
  ensures forall houses: seq<int> :: is_valid_robbery(houses, nums) ==> total_loot(houses, nums) <= max_amount
  ensures exists houses: seq<int> :: is_valid_robbery(houses, nums) && total_loot(houses, nums) == max_amount
//== solution
ghost predicate all_below(h: seq<int>, b: int)
{
  forall k: int :: 0 <= k < |h| ==> h[k] < b
}

ghost predicate loot_cap(nums: seq<int>, b: int, m: int)
{
  forall h: seq<int> :: is_valid_robbery(h, nums) && all_below(h, b) ==> total_loot(h, nums) <= m
}

lemma gap(h: seq<int>, nums: seq<int>, j: int, k: int)
  requires is_valid_robbery(h, nums)
  requires 0 <= j < k < |h|
  ensures h[j] + 2 <= h[k]
  decreases k - j
{
  if k > j + 1 {
    gap(h, nums, j, k - 1);
  }
}

lemma loot_snoc(h: seq<int>, x: int, nums: seq<int>)
  ensures total_loot(h + [x], nums) == total_loot(h, nums) + (if 0 <= x < |nums| then nums[x] else 0)
  decreases |h|
{
  if |h| == 0 {
    assert (h + [x])[1..] == [];
  } else {
    assert (h + [x])[1..] == h[1..] + [x];
    loot_snoc(h[1..], x, nums);
  }
}

lemma snoc_valid(h: seq<int>, x: int, nums: seq<int>)
  requires is_valid_robbery(h, nums)
  requires all_below(h, x - 1)
  requires 0 <= x < |nums|
  ensures is_valid_robbery(h + [x], nums)
  ensures all_below(h + [x], x + 1)
{
}

lemma cap_empty(nums: seq<int>, b: int)
  requires b <= 0
  ensures loot_cap(nums, b, 0)
{
  forall h: seq<int> | is_valid_robbery(h, nums) && all_below(h, b)
    ensures total_loot(h, nums) <= 0
  {
    if |h| > 0 {
      assert 0 <= h[0] < b;
    }
  }
}

lemma loot_step(nums: seq<int>, i: int, prev: int, cur: int, m: int, h: seq<int>)
  requires 0 <= i < |nums|
  requires 0 <= prev <= cur
  requires loot_cap(nums, i - 1, prev)
  requires loot_cap(nums, i, cur)
  requires cur <= m && prev + nums[i] <= m
  requires is_valid_robbery(h, nums)
  requires all_below(h, i + 1)
  ensures total_loot(h, nums) <= m
{
  if |h| > 0 {
    var last := |h| - 1;
    if h[last] < i {
      forall k | 0 <= k < last {
        gap(h, nums, k, last);
      }
      assert all_below(h, i);
    } else {
      var t := h[..last];
      assert h == t + [i];
      loot_snoc(t, i, nums);
      forall k | 0 <= k < last {
        gap(h, nums, k, last);
      }
      assert is_valid_robbery(t, nums);
      assert all_below(t, i - 1);
    }
  }
}

lemma loot_final(nums: seq<int>, cur: int, h: seq<int>)
  requires loot_cap(nums, |nums|, cur)
  requires is_valid_robbery(h, nums)
  ensures total_loot(h, nums) <= cur
{
  assert all_below(h, |nums|);
}

method rob(nums: vec<i64>) returns (max_amount: i64)
  requires |nums| <= 100
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] <= 10000
  ensures max_amount >= 0
  ensures forall houses: seq<int> :: is_valid_robbery(houses, nums) ==> total_loot(houses, nums) <= max_amount
  ensures exists houses: seq<int> :: is_valid_robbery(houses, nums) && total_loot(houses, nums) == max_amount
{
  var prev, cur := 0, 0;
  ghost var wp: seq<int> := [];
  ghost var wc: seq<int> := [];
  cap_empty(nums, -1);
  cap_empty(nums, 0);
  var i := 0;
  while i < |nums|
    invariant 0 <= i <= |nums|
    invariant 0 <= prev <= cur <= 10000 * i
    invariant is_valid_robbery(wp, nums) && all_below(wp, i - 1) && total_loot(wp, nums) == prev
    invariant is_valid_robbery(wc, nums) && all_below(wc, i) && total_loot(wc, nums) == cur
    invariant loot_cap(nums, i - 1, prev) && loot_cap(nums, i, cur)
  {
    var robbed := prev + nums[i];
    if robbed > cur {
      forall h: seq<int> | is_valid_robbery(h, nums) && all_below(h, i + 1)
        ensures total_loot(h, nums) <= robbed
      {
        loot_step(nums, i, prev, cur, robbed, h);
      }
      loot_snoc(wp, i, nums);
      snoc_valid(wp, i, nums);
      wp, wc := wc, wp + [i];
      prev, cur := cur, robbed;
    } else {
      forall h: seq<int> | is_valid_robbery(h, nums) && all_below(h, i + 1)
        ensures total_loot(h, nums) <= cur
      {
        loot_step(nums, i, prev, cur, cur, h);
      }
      wp := wc;
      prev := cur;
    }
    i := i + 1;
  }
  forall h: seq<int> | is_valid_robbery(h, nums)
    ensures total_loot(h, nums) <= cur
  {
    loot_final(nums, cur, h);
  }
  max_amount := cur;
}
