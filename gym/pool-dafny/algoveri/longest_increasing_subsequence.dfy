//== preamble
ghost predicate is_valid_is(s: seq<int>, indices: seq<int>)
{
  (forall k: int, m: int :: 0 <= k && (k < m && m < |indices|) ==> indices[k] < indices[m])
  && ((forall k: int :: 0 <= k && k < |indices| ==> 0 <= indices[k] && indices[k] < |s|)
      && (forall k: int, m: int :: 0 <= k && (k < m && m < |indices|) ==> s[indices[k]] < s[indices[m]]))
}
//== signature
method longest_increasing_subsequence(s: vec<i64>) returns (result: i64)
  requires |s| <= 9223372036854775807
  ensures result >= 0
  ensures forall sub: seq<int> :: is_valid_is(s, sub) && |sub| > 0 ==> |sub| <= result
  ensures exists sub: seq<int> :: is_valid_is(s, sub) && |sub| == result
//== solution
// The reference's own ghost predicates, which the port's frozen spec doesn't use.
ghost predicate ends_at(s: seq<int>, w: seq<int>, j: int)
{
  (is_valid_is(s, w) && |w| > 0) && w[|w| - 1] == j
}

ghost predicate ub(s: seq<int>, j: int, b: int)
{
  forall sub: seq<int> :: ends_at(s, sub, j) ==> |sub| <= b
}

ghost predicate all_ub(s: seq<int>, dp: seq<int>, i: int)
{
  forall j: int :: (0 <= j && j < i) && j < |dp| ==> ub(s, j, dp[j])
}

ghost predicate wits(s: seq<int>, dp: seq<int>, wit: seq<seq<int>>, i: int)
{
  forall j: int :: (0 <= j && j < i) && (j < |dp| && j < |wit|) ==> ends_at(s, wit[j], j) && |wit[j]| == dp[j]
}

ghost predicate dominated(s: seq<int>, dp: seq<int>, k: int, i: int, b: int)
{
  forall j: int :: ((0 <= j && j < k) && (j < |dp| && j < |s|)) && ((0 <= i && i < |s|) && s[j] < s[i]) ==> dp[j] < b
}

ghost predicate capped(dp: seq<int>, i: int, b: int)
{
  forall j: int :: (0 <= j && j < i) && j < |dp| ==> 1 <= dp[j] && (dp[j] <= j + 1 && dp[j] <= b)
}

lemma step_dom(s: seq<int>, dp: seq<int>, k: int, i: int, b: int, b2: int)
  requires dominated(s, dp, k, i, b)
  requires b <= b2
  requires 0 <= k < i
  requires i < |s| && |dp| == i
  requires s[k] < s[i] ==> dp[k] < b2
  ensures dominated(s, dp, k + 1, i, b2)
{
}

lemma step_push(s: seq<int>, dp0: seq<int>, wit0: seq<seq<int>>, dp: seq<int>, wit: seq<seq<int>>,
                i: int, cur: int, cw: seq<int>, best: int, best2: int)
  requires wits(s, dp0, wit0, i) && all_ub(s, dp0, i) && capped(dp0, i, best)
  requires ub(s, i, cur) && ends_at(s, cw, i) && |cw| == cur
  requires 1 <= cur <= i + 1 && best <= best2 && cur <= best2 && i >= 0
  requires |dp0| == i && |wit0| == i && dp == dp0 + [cur] && wit == wit0 + [cw]
  ensures wits(s, dp, wit, i + 1)
  ensures all_ub(s, dp, i + 1)
  ensures capped(dp, i + 1, best2)
{
  forall j: int | 0 <= j < i + 1
    ensures ends_at(s, wit[j], j) && |wit[j]| == dp[j]
  {
    if j < i {
      assert wit[j] == wit0[j] && dp[j] == dp0[j];
    }
  }
  forall j: int | 0 <= j < i + 1
    ensures ub(s, j, dp[j])
  {
    if j < i {
      assert dp[j] == dp0[j];
    }
  }
}

lemma extend(s: seq<int>, w: seq<int>, k: int, i: int)
  requires ends_at(s, w, k)
  requires k < i < |s|
  requires s[k] < s[i]
  ensures ends_at(s, w + [i], i)
  ensures |w + [i]| == |w| + 1
{
  var v := w + [i];
  forall a: int, c: int | 0 <= a < c < |v|
    ensures v[a] < v[c] && s[v[a]] < s[v[c]]
  {
    if c == |v| - 1 && a < |w| - 1 {
      assert w[a] < w[|w| - 1];
      assert s[w[a]] < s[w[|w| - 1]];
    }
  }
}

lemma drop_last(s: seq<int>, sub: seq<int>)
  requires is_valid_is(s, sub)
  requires |sub| >= 2
  ensures ends_at(s, sub[..|sub| - 1], sub[|sub| - 2])
  ensures 0 <= sub[|sub| - 2] < sub[|sub| - 1]
  ensures s[sub[|sub| - 2]] < s[sub[|sub| - 1]]
  ensures |sub[..|sub| - 1]| == |sub| - 1
{
}

lemma bound_at(s: seq<int>, dp: seq<int>, i: int, b: int, sub: seq<int>)
  requires all_ub(s, dp, i)
  requires dominated(s, dp, i, i, b)
  requires b >= 1
  requires 0 <= i < |s|
  requires |dp| == i
  requires ends_at(s, sub, i)
  ensures |sub| <= b
{
  if |sub| >= 2 {
    drop_last(s, sub);
    var j := sub[|sub| - 2];
    assert ub(s, j, dp[j]);
    assert ends_at(s, sub[..|sub| - 1], j);
  }
}

lemma top(s: seq<int>, dp: seq<int>, b: int, sub: seq<int>)
  requires all_ub(s, dp, |s|)
  requires capped(dp, |s|, b)
  requires |dp| == |s|
  requires is_valid_is(s, sub)
  requires |sub| > 0
  ensures |sub| <= b
{
  var j := sub[|sub| - 1];
  assert ends_at(s, sub, j);
  assert ub(s, j, dp[j]);
}

method longest_increasing_subsequence(s: vec<i64>) returns (result: i64)
  requires |s| <= 9223372036854775807
  ensures result >= 0
  ensures forall sub: seq<int> :: is_valid_is(s, sub) && |sub| > 0 ==> |sub| <= result
  ensures exists sub: seq<int> :: is_valid_is(s, sub) && |sub| == result
{
  var n := |s|;
  var dp: seq<int> := [];
  ghost var wit: seq<seq<int>> := [];
  var best := 0;
  ghost var bw: seq<int> := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |dp| == i && |wit| == i
    invariant capped(dp, i, best)
    invariant 0 <= best <= i
    invariant is_valid_is(s, bw) && |bw| == best
    invariant wits(s, dp, wit, i)
    invariant all_ub(s, dp, i)
  {
    var cur := 1;
    ghost var cw: seq<int> := [i];
    var k := 0;
    while k < i
      invariant 0 <= k <= i
      invariant 1 <= cur <= k + 1
      invariant ends_at(s, cw, i) && |cw| == cur
      invariant dominated(s, dp, k, i, cur)
    {
      if s[k] < s[i] && dp[k] + 1 > cur {
        extend(s, wit[k], k, i);
        step_dom(s, dp, k, i, cur, dp[k] + 1);
        cw := wit[k] + [i];
        cur := dp[k] + 1;
      } else {
        step_dom(s, dp, k, i, cur, cur);
      }
      k := k + 1;
    }
    forall sub: seq<int> | ends_at(s, sub, i)
      ensures |sub| <= cur
    {
      bound_at(s, dp, i, cur, sub);
    }
    assert ub(s, i, cur);
    ghost var dp0, wit0, best0 := dp, wit, best;
    dp := dp + [cur];
    wit := wit + [cw];
    if cur > best {
      best := cur;
      bw := cw;
    }
    step_push(s, dp0, wit0, dp, wit, i, cur, cw, best0, best);
    i := i + 1;
  }
  forall sub: seq<int> | is_valid_is(s, sub) && |sub| > 0
    ensures |sub| <= best
  {
    top(s, dp, best, sub);
  }
  result := best;
}
