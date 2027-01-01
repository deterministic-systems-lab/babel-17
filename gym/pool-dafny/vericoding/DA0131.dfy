//== preamble
ghost function count_negative_temp_days(temps: seq<int>): int
  decreases |temps|
{
  if |temps| == 0 then 0 else (if temps[0] < 0 then 1 else 0) + count_negative_temp_days(temps[1..])
}

ghost function count_winter(winter: seq<bool>): int
  decreases |winter|
{
  if |winter| == 0 then 0 else (if winter[0] then 1 else 0) + count_winter(winter[1..])
}

ghost function changes(winter: seq<bool>, prev: bool): int
  decreases |winter|
{
  if |winter| == 0 then 0 else (if winter[0] == prev then 0 else 1) + changes(winter[1..], winter[0])
}

ghost predicate valid_plan(temps: seq<int>, k: int, winter: seq<bool>)
{
  |winter| == |temps|
  && ((forall i: int :: ((0 <= i && i < |temps|) && temps[i] < 0) ==> winter[i])
      && count_winter(winter) <= k)
}
//== signature
method solve(temps: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |temps| ==> -20 <= temps[i] && temps[i] <= 20
  requires |temps| == n
  requires n >= 1
  requires k >= 0
  requires k <= n
  requires k < 9223372036854775807
  ensures (result == -1) == (count_negative_temp_days(temps) > k)
  ensures result != -1 ==> result >= 0
  ensures result == 0 ==> (forall i: int :: 0 <= i && i < n ==> temps[i] >= 0)
  ensures result > 0 ==> (exists i: int :: (0 <= i && i < n) && temps[i] < 0)
  ensures result != -1 ==> (exists winter: seq<bool> :: (|winter| == n && valid_plan(temps, k, winter)) && changes(winter, false) == result)
  ensures result != -1 ==> (forall winter: seq<bool> :: (|winter| == n && valid_plan(temps, k, winter)) ==> changes(winter, false) >= result)
//== solution
// the fewest changes over temps t, with r winter days left and c the tires of the day before
ghost function opt(t: seq<int>, r: int, c: bool): int
  requires count_negative_temp_days(t) <= r
  decreases |t|
{
  if |t| == 0
  then 0
  else if t[0] < 0
  then (if c then 0 else 1) + opt(t[1..], r - 1, true)
  else
    var summer := (if c then 1 else 0) + opt(t[1..], r, false);
    if r >= 1 && count_negative_temp_days(t[1..]) <= r - 1
    then
      var winter := (if c then 0 else 1) + opt(t[1..], r - 1, true);
      if summer <= winter then summer else winter
    else summer
}

lemma cn_range(t: seq<int>)
  ensures 0 <= count_negative_temp_days(t) <= |t|
  decreases |t|
{
  if |t| > 0 {
    cn_range(t[1..]);
  }
}

lemma opt_range(t: seq<int>, r: int, c: bool)
  requires count_negative_temp_days(t) <= r
  ensures 0 <= opt(t, r, c) <= |t|
  decreases |t|
{
  if |t| > 0 {
    if t[0] < 0 {
      opt_range(t[1..], r - 1, true);
    } else {
      opt_range(t[1..], r, false);
      if r >= 1 && count_negative_temp_days(t[1..]) <= r - 1 {
        opt_range(t[1..], r - 1, true);
      }
    }
  }
}

lemma covers_cn(t: seq<int>, w: seq<bool>)
  requires |w| == |t|
  requires forall i: int :: 0 <= i < |t| && t[i] < 0 ==> w[i]
  ensures count_negative_temp_days(t) <= count_winter(w)
  decreases |t|
{
  if |t| > 0 {
    assert forall i: int :: 0 <= i < |t[1..]| && t[1..][i] < 0 ==> w[1..][i];
    covers_cn(t[1..], w[1..]);
  }
}

lemma lower(t: seq<int>, w: seq<bool>, r: int, c: bool)
  requires valid_plan(t, r, w)
  ensures count_negative_temp_days(t) <= r
  ensures changes(w, c) >= opt(t, r, c)
  decreases |t|
{
  covers_cn(t, w);
  if |t| > 0 {
    var tl, wl := t[1..], w[1..];
    assert forall i: int :: 0 <= i < |tl| && tl[i] < 0 ==> wl[i];
    covers_cn(tl, wl);
    cn_range(tl);
    if w[0] {
      assert valid_plan(tl, r - 1, wl);
      lower(tl, wl, r - 1, true);
    } else {
      assert t[0] >= 0;
      assert valid_plan(tl, r, wl);
      lower(tl, wl, r, false);
    }
  }
}

lemma plan_exists(t: seq<int>, r: int, c: bool)
  requires count_negative_temp_days(t) <= r
  ensures exists w: seq<bool> :: (|w| == |t| && valid_plan(t, r, w)) && changes(w, c) == opt(t, r, c)
  decreases |t|
{
  cn_range(t);
  if |t| == 0 {
    var e: seq<bool> := [];
    assert valid_plan(t, r, e);
    assert (|e| == |t| && valid_plan(t, r, e)) && changes(e, c) == opt(t, r, c);
  } else {
    var tl := t[1..];
    var pick := t[0] < 0
      || ((r >= 1 && count_negative_temp_days(tl) <= r - 1)
          && (if c then 0 else 1) + opt(tl, r - 1, true) < (if c then 1 else 0) + opt(tl, r, false));
    var rr := if pick then r - 1 else r;
    assert count_negative_temp_days(tl) <= rr;
    assert opt(t, r, c) == (if pick == c then 0 else 1) + opt(tl, rr, pick);
    plan_exists(tl, rr, pick);
    var w2 :| (|w2| == |tl| && valid_plan(tl, rr, w2)) && changes(w2, pick) == opt(tl, rr, pick);
    var w := [pick] + w2;
    assert w[0] == pick && w[1..] == w2;
    assert count_winter(w) == (if pick then 1 else 0) + count_winter(w2);
    assert changes(w, c) == (if pick == c then 0 else 1) + changes(w2, pick);
    assert forall i: int :: 1 <= i < |t| ==> w[i] == w2[i - 1] && t[i] == tl[i - 1];
    assert valid_plan(t, r, w);
    assert (|w| == |t| && valid_plan(t, r, w)) && changes(w, c) == opt(t, r, c);
  }
}

lemma zero_all(t: seq<int>, r: int)
  requires count_negative_temp_days(t) <= r
  requires opt(t, r, false) == 0
  ensures forall i: int :: 0 <= i < |t| ==> t[i] >= 0
  decreases |t|
{
  if |t| > 0 {
    var tl := t[1..];
    cn_range(tl);
    if t[0] < 0 {
      opt_range(tl, r - 1, true);
    } else {
      opt_range(tl, r, false);
      if r >= 1 && count_negative_temp_days(tl) <= r - 1 {
        opt_range(tl, r - 1, true);
      }
      assert opt(tl, r, false) == 0;
      zero_all(tl, r);
      assert forall i: int :: 1 <= i < |t| ==> t[i] == tl[i - 1];
    }
  }
}

lemma pos_neg(t: seq<int>, r: int)
  requires count_negative_temp_days(t) <= r
  requires opt(t, r, false) > 0
  ensures exists i: int :: (0 <= i < |t|) && t[i] < 0
  decreases |t|
{
  if |t| > 0 {
    if t[0] < 0 {
      assert (0 <= 0 < |t|) && t[0] < 0;
    } else {
      var tl := t[1..];
      cn_range(tl);
      opt_range(tl, r, false);
      if r >= 1 && count_negative_temp_days(tl) <= r - 1 {
        opt_range(tl, r - 1, true);
      }
      assert opt(tl, r, false) > 0;
      pos_neg(tl, r);
      var j :| (0 <= j < |tl|) && tl[j] < 0;
      assert t[j + 1] == tl[j];
      assert (0 <= j + 1 < |t|) && t[j + 1] < 0;
    }
  }
}

method solve(temps: vec<i64>, n: i64, k: i64) returns (result: i64)
  requires forall i: int :: 0 <= i && i < |temps| ==> -20 <= temps[i] && temps[i] <= 20
  requires |temps| == n
  requires n >= 1
  requires k >= 0
  requires k <= n
  requires k < 9223372036854775807
  ensures (result == -1) == (count_negative_temp_days(temps) > k)
  ensures result != -1 ==> result >= 0
  ensures result == 0 ==> (forall i: int :: 0 <= i && i < n ==> temps[i] >= 0)
  ensures result > 0 ==> (exists i: int :: (0 <= i && i < n) && temps[i] < 0)
  ensures result != -1 ==> (exists winter: seq<bool> :: (|winter| == n && valid_plan(temps, k, winter)) && changes(winter, false) == result)
  ensures result != -1 ==> (forall winter: seq<bool> :: (|winter| == n && valid_plan(temps, k, winter)) ==> changes(winter, false) >= result)
{
  // fa[r] and fb[r]: opt(temps[i..], r, false) and opt(temps[i..], r, true), for r from negs to k
  var fa: seq<int> := seq(k + 1, r => 0);
  var fb: seq<int> := seq(k + 1, r => 0);
  var negs := 0;
  var i := n;
  assert temps[n..] == [];
  while i > 0
    invariant 0 <= i <= n
    invariant |fa| == k + 1 && |fb| == k + 1
    invariant negs == count_negative_temp_days(temps[i..])
    invariant forall r: int :: negs <= r <= k ==> fa[r] == opt(temps[i..], r, false) && fb[r] == opt(temps[i..], r, true)
    decreases i
  {
    i := i - 1;
    var d := temps[i];
    ghost var tt := temps[i..];
    assert tt[1..] == temps[i + 1..] && tt[0] == d;
    cn_range(temps[i + 1..]);
    var na := seq(k + 1, r requires 0 <= r < k + 1 =>
      if d < 0 then (if r >= 1 then 1 + fb[r - 1] else 0)
      else if r >= 1 && negs <= r - 1 then (if fa[r] <= 1 + fb[r - 1] then fa[r] else 1 + fb[r - 1])
      else fa[r]);
    var nb := seq(k + 1, r requires 0 <= r < k + 1 =>
      if d < 0 then (if r >= 1 then fb[r - 1] else 0)
      else if r >= 1 && negs <= r - 1 then (if 1 + fa[r] <= fb[r - 1] then 1 + fa[r] else fb[r - 1])
      else 1 + fa[r]);
    var negs2 := if d < 0 then negs + 1 else negs;
    assert negs2 == count_negative_temp_days(tt);
    forall r: int | negs2 <= r <= k
      ensures na[r] == opt(tt, r, false) && nb[r] == opt(tt, r, true)
    {
    }
    fa, fb, negs := na, nb, negs2;
  }
  assert temps[0..] == temps;
  if negs > k {
    return -1;
  }
  var res := fa[k];
  opt_range(temps, k, false);
  if res == 0 {
    zero_all(temps, k);
  }
  if res > 0 {
    pos_neg(temps, k);
  }
  plan_exists(temps, k, false);
  forall w: seq<bool> | |w| == n && valid_plan(temps, k, w)
    ensures changes(w, false) >= res
  {
    lower(temps, w, k, false);
  }
  return res;
}
