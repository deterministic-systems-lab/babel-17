//== preamble
ghost predicate occurs(s: seq<int>, lo: int, hi: int, x: int)
  requires 0 <= lo
  requires hi <= |s|
{
  exists p: int :: (lo <= p && p < hi) && s[p] == x
}

ghost function distinct(s: seq<int>, lo: int, hi: int): int
  requires 0 <= lo
  requires lo <= hi
  requires hi <= |s|
  decreases hi - lo
{
  if hi == lo then 0
  else distinct(s, lo, hi - 1) + (if occurs(s, lo, hi - 1, s[hi - 1]) then 0 else 1)
}

ghost function row(s: seq<int>, lo: int, hi: int): int
  requires 0 <= lo
  requires lo <= hi
  requires hi <= |s|
  decreases hi - lo
{
  if hi == lo then 0 else row(s, lo, hi - 1) + distinct(s, lo, hi) * distinct(s, lo, hi)
}

ghost function total(s: seq<int>, k: int): int
  requires 0 <= k
  requires k <= |s|
  decreases k
{
  if k == 0 then 0 else total(s, k - 1) + row(s, k - 1, |s|)
}
//== signature
method solution(nums: vec<i64>) returns (result: i64)
  requires 1 <= |nums|
  requires |nums| <= 100
  requires forall i: int :: (0 <= i && i < |nums|) ==> (nums[i] >= 1 && nums[i] <= 100)
  ensures result >= 0
  ensures result == total(nums, |nums|)
//== solution
lemma occurs_step(s: seq<int>, lo: int, hi: int)
  requires 0 <= lo <= hi < |s|
  ensures forall v: int :: occurs(s, lo, hi + 1, v) <==> occurs(s, lo, hi, v) || s[hi] == v
{
  forall v: int
    ensures occurs(s, lo, hi + 1, v) <==> occurs(s, lo, hi, v) || s[hi] == v
  {
    if occurs(s, lo, hi + 1, v) {
      var p :| (lo <= p && p < hi + 1) && s[p] == v;
      if p < hi {
        assert occurs(s, lo, hi, v);
      }
    }
    if s[hi] == v {
      assert (lo <= hi && hi < hi + 1) && s[hi] == v;
    }
    if occurs(s, lo, hi, v) {
      var p :| (lo <= p && p < hi) && s[p] == v;
      assert (lo <= p && p < hi + 1) && s[p] == v;
    }
  }
}

lemma square_bound(d: int)
  requires 0 <= d <= 100
  ensures 0 <= d * d <= 10000
{
  assert d * d <= 100 * d;
}

method solution(nums: vec<i64>) returns (result: i64)
  requires 1 <= |nums|
  requires |nums| <= 100
  requires forall i: int :: (0 <= i && i < |nums|) ==> (nums[i] >= 1 && nums[i] <= 100)
  ensures result >= 0
  ensures result == total(nums, |nums|)
{
  var n := |nums|;
  var acc: int := 0;
  var lo := 0;
  while lo < n
    invariant 0 <= lo <= n
    invariant acc == total(nums, lo)
    invariant 0 <= acc <= 1000000 * lo
  {
    // seen[v]: v occurs in nums[lo..hi]
    var seen := new bool[101](_ => false);
    var d: int := 0;
    var hi := lo;
    while hi < n
      invariant lo <= hi <= n
      invariant d == distinct(nums, lo, hi)
      invariant 0 <= d <= hi - lo
      invariant forall v: int :: 0 <= v < 101 ==> (seen[v] <==> occurs(nums, lo, hi, v))
      invariant acc == total(nums, lo) + row(nums, lo, hi)
      invariant 0 <= acc <= 1000000 * lo + 10000 * (hi - lo)
    {
      var x := nums[hi];
      occurs_step(nums, lo, hi);
      assert distinct(nums, lo, hi + 1) == d + (if occurs(nums, lo, hi, x) then 0 else 1);
      if !seen[x] {
        d := d + 1;
        seen[x] := true;
      }
      hi := hi + 1;
      square_bound(d);
      var sq := d * d;
      assert row(nums, lo, hi) == row(nums, lo, hi - 1) + sq;
      acc := acc + sq;
    }
    assert total(nums, lo + 1) == total(nums, lo) + row(nums, lo, n);
    lo := lo + 1;
  }
  result := acc;
}
