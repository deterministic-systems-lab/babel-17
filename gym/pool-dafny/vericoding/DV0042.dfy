//== preamble
ghost function subset_product(nums: seq<int>, chosen: seq<bool>): int
  requires |chosen| <= |nums|
  decreases |chosen|
{
  if |chosen| == 0 then 1 else (if chosen[0] then nums[0] else 1) * subset_product(nums[1..], chosen[1..])
}
//== signature
method max_strength(nums: vec<i64>) returns (result: i64)
  requires |nums| > 0
  requires forall chosen: seq<bool> :: |chosen| == |nums| ==> in_i64(subset_product(nums, chosen))
  ensures exists i: int :: (0 <= i && i < |nums|) && result >= nums[i]
  ensures forall chosen: seq<bool> :: (|chosen| == |nums| && true in chosen) ==> subset_product(nums, chosen) <= result
  ensures exists chosen: seq<bool> :: (|chosen| == |nums| && true in chosen) && subset_product(nums, chosen) == result
//== solution
function max2(a: int, b: int): int
{
  if a >= b then a else b
}

function min2(a: int, b: int): int
{
  if a <= b then a else b
}

// the greatest (top) or least product of a non-empty subset of s; the port calls ext(s[1..], top)
// twice for each top, bound once here with var
ghost function ext(s: seq<int>, top: bool): int
  requires |s| >= 1
  decreases |s|
{
  if |s| == 1 then s[0]
  else
    var h := ext(s[1..], true);
    var l := ext(s[1..], false);
    if top then max2(max2(h, s[0]), max2(s[0] * h, s[0] * l))
    else min2(min2(l, s[0]), min2(s[0] * h, s[0] * l))
}

lemma ext_step(s: seq<int>, j: int)
  requires 0 <= j && j + 1 < |s|
  ensures ext(s[j..], true) == max2(max2(ext(s[j + 1..], true), s[j]), max2(s[j] * ext(s[j + 1..], true), s[j] * ext(s[j + 1..], false)))
  ensures ext(s[j..], false) == min2(min2(ext(s[j + 1..], false), s[j]), min2(s[j] * ext(s[j + 1..], true), s[j] * ext(s[j + 1..], false)))
{
  assert s[j..][1..] == s[j + 1..];
  assert s[j..][0] == s[j];
}

lemma none_one(s: seq<int>, c: seq<bool>)
  requires |c| <= |s|
  requires !(true in c)
  ensures subset_product(s, c) == 1
  decreases |c|
{
  if |c| > 0 {
    assert c == [c[0]] + c[1..];
    assert !(true in c[1..]);
    none_one(s[1..], c[1..]);
  }
}

lemma mul_mono(x: int, a: int, b: int)
  requires a <= b
  ensures x >= 0 ==> x * a <= x * b
  ensures x < 0 ==> x * a >= x * b
{
  var d := b - a;
  assert x * b == x * a + x * d;
  if x >= 0 {
    assert x * d >= 0;
  } else {
    assert x * d <= 0;
  }
}

lemma mul_between(x: int, l: int, p: int, h: int)
  requires l <= p <= h
  ensures min2(x * h, x * l) <= x * p <= max2(x * h, x * l)
{
  mul_mono(x, l, p);
  mul_mono(x, p, h);
}

lemma unfold_product(s: seq<int>, c: seq<bool>)
  requires 1 <= |c| <= |s|
  ensures subset_product(s, c) == (if c[0] then s[0] else 1) * subset_product(s[1..], c[1..])
  ensures (true in c) == (c[0] || true in c[1..])
{
  assert c == [c[0]] + c[1..];
}

lemma upper(s: seq<int>, c: seq<bool>)
  requires |s| >= 1
  requires |c| == |s|
  requires true in c
  ensures ext(s, false) <= subset_product(s, c) <= ext(s, true)
  decreases |s|
{
  unfold_product(s, c);
  var x, r, cr := s[0], s[1..], c[1..];
  if |s| == 1 {
    assert !(true in cr);
    none_one(r, cr);
  } else {
    var h, l := ext(r, true), ext(r, false);
    assert ext(s, true) == max2(max2(h, x), max2(x * h, x * l));
    assert ext(s, false) == min2(min2(l, x), min2(x * h, x * l));
    if true in cr {
      upper(r, cr);
      var p := subset_product(r, cr);
      if c[0] {
        mul_between(x, l, p, h);
        assert subset_product(s, c) == x * p;
      } else {
        assert subset_product(s, c) == p;
      }
    } else {
      none_one(r, cr);
      assert subset_product(s, c) == x;
    }
  }
}

lemma cons(b: bool, c: seq<bool>)
  ensures |[b] + c| == |c| + 1
  ensures ([b] + c)[0] == b
  ensures ([b] + c)[1..] == c
  ensures (true in [b] + c) == (b || true in c)
{
}

lemma attain(s: seq<int>, top: bool)
  requires |s| >= 1
  ensures exists c: seq<bool> :: (|c| == |s| && true in c) && subset_product(s, c) == ext(s, top)
  decreases |s|
{
  var x, r := s[0], s[1..];
  var z := seq(|s| - 1, k => false);
  assert !(true in z);
  none_one(r, z);
  var mx := [true] + z;
  cons(true, z);
  unfold_product(s, mx);
  assert subset_product(s, mx) == x;
  if |s| == 1 {
    assert (|mx| == |s| && true in mx) && subset_product(s, mx) == ext(s, top);
  } else {
    var h, l := ext(r, true), ext(r, false);
    attain(r, true);
    var ch :| (|ch| == |r| && true in ch) && subset_product(r, ch) == h;
    attain(r, false);
    var cl :| (|cl| == |r| && true in cl) && subset_product(r, cl) == l;
    var mh, ml, mxh, mxl := [false] + ch, [false] + cl, [true] + ch, [true] + cl;
    cons(false, ch);
    cons(false, cl);
    cons(true, ch);
    cons(true, cl);
    unfold_product(s, mh);
    unfold_product(s, ml);
    unfold_product(s, mxh);
    unfold_product(s, mxl);
    assert subset_product(s, mh) == h;
    assert subset_product(s, ml) == l;
    assert subset_product(s, mxh) == x * h;
    assert subset_product(s, mxl) == x * l;
    var e := ext(s, top);
    assert ext(s, true) == max2(max2(h, x), max2(x * h, x * l));
    assert ext(s, false) == min2(min2(l, x), min2(x * h, x * l));
    if e == h {
      assert (|mh| == |s| && true in mh) && subset_product(s, mh) == e;
    } else if e == l {
      assert (|ml| == |s| && true in ml) && subset_product(s, ml) == e;
    } else if e == x {
      assert (|mx| == |s| && true in mx) && subset_product(s, mx) == e;
    } else if e == x * h {
      assert (|mxh| == |s| && true in mxh) && subset_product(s, mxh) == e;
    } else {
      assert (|mxl| == |s| && true in mxl) && subset_product(s, mxl) == e;
    }
  }
}

lemma upper_first(s: seq<int>)
  requires |s| >= 1
  ensures ext(s, true) >= s[0]
{
}

method max_strength(nums: vec<i64>) returns (result: i64)
  requires |nums| > 0
  requires forall chosen: seq<bool> :: |chosen| == |nums| ==> in_i64(subset_product(nums, chosen))
  ensures exists i: int :: (0 <= i && i < |nums|) && result >= nums[i]
  ensures forall chosen: seq<bool> :: (|chosen| == |nums| && true in chosen) ==> subset_product(nums, chosen) <= result
  ensures exists chosen: seq<bool> :: (|chosen| == |nums| && true in chosen) && subset_product(nums, chosen) == result
{
  var n := |nums|;
  var i := n - 1;
  var mx: int := nums[i];
  var mn: int := nums[i];
  assert |nums[i..]| == 1 && nums[i..][0] == nums[i];
  while i > 0
    invariant 0 <= i < n
    invariant mx == ext(nums[i..], true)
    invariant mn == ext(nums[i..], false)
    decreases i
  {
    var j := i - 1;
    var x: int := nums[j];
    ext_step(nums, j);
    var a, b := x * mx, x * mn;
    mx, mn := max2(max2(mx, x), max2(a, b)), min2(min2(mn, x), min2(a, b));
    i := j;
  }
  assert nums[0..] == nums;
  forall c: seq<bool> | |c| == |nums| && true in c
    ensures subset_product(nums, c) <= mx
  {
    upper(nums, c);
  }
  attain(nums, true);
  ghost var w :| (|w| == |nums| && true in w) && subset_product(nums, w) == mx;
  assert in_i64(subset_product(nums, w));
  upper_first(nums);
  result := mx;
  assert 0 <= 0 && 0 < |nums| && result >= nums[0];
}
