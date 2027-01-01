//== preamble
ghost function with_parity(s: seq<int>, p: int): seq<int>
  decreases |s|
{
  if |s| == 0 then []
  else if tmod(s[|s| - 1], 2) == p then with_parity(s[..|s| - 1], p) + [s[|s| - 1]]
  else with_parity(s[..|s| - 1], p)
}
//== signature
method partition_evens_odds(nums: vec<i64>) returns (evens: vec<i64>, odds: vec<i64>)
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  ensures forall i: int :: 0 <= i < |evens| ==> evens[i] >= 0
  ensures forall i: int :: 0 <= i < |odds| ==> odds[i] >= 0
  ensures forall i: int :: 0 <= i < |evens| ==> tmod(evens[i], 2) == 0
  ensures forall i: int :: 0 <= i < |odds| ==> tmod(odds[i], 2) == 1
  ensures evens == with_parity(nums, 0)
  ensures odds == with_parity(nums, 1)
//== solution
lemma parity_elems(s: seq<int>, p: int)
  requires forall i: int :: 0 <= i < |s| ==> s[i] >= 0
  ensures forall j: int :: 0 <= j < |with_parity(s, p)| ==> with_parity(s, p)[j] >= 0
  ensures forall j: int :: 0 <= j < |with_parity(s, p)| ==> tmod(with_parity(s, p)[j], 2) == p
  decreases |s|
{
  if |s| > 0 {
    parity_elems(s[..|s| - 1], p);
  }
}

method partition_evens_odds(nums: vec<i64>) returns (evens: vec<i64>, odds: vec<i64>)
  requires forall i: int :: 0 <= i < |nums| ==> nums[i] >= 0
  ensures forall i: int :: 0 <= i < |evens| ==> evens[i] >= 0
  ensures forall i: int :: 0 <= i < |odds| ==> odds[i] >= 0
  ensures forall i: int :: 0 <= i < |evens| ==> tmod(evens[i], 2) == 0
  ensures forall i: int :: 0 <= i < |odds| ==> tmod(odds[i], 2) == 1
  ensures evens == with_parity(nums, 0)
  ensures odds == with_parity(nums, 1)
{
  evens := [];
  odds := [];
  var i := 0;
  while i < |nums|
    invariant 0 <= i <= |nums|
    invariant |evens| + |odds| <= i
    invariant evens == with_parity(nums[..i], 0)
    invariant odds == with_parity(nums[..i], 1)
    decreases |nums| - i
  {
    var x := nums[i];
    assert nums[..i + 1][..i] == nums[..i];
    assert tmod(x, 2) == x % 2;
    if x % 2 == 0 {
      evens := evens + [x];
    } else {
      odds := odds + [x];
    }
    i := i + 1;
  }
  assert nums[..|nums|] == nums;
  parity_elems(nums, 0);
  parity_elems(nums, 1);
}
