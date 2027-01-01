//== preamble
ghost function sum(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else s[0] + sum(s[1..])
}

ghost function split_score(a: seq<int>, split_pos: int, p: int): int
  requires 0 < split_pos && split_pos < |a|
  requires p >= 2
{
  tmod(sum(a[..split_pos]), p) + tmod(sum(a[split_pos..]), p)
}

ghost function max_seq(s: seq<int>): int
  requires |s| > 0
  decreases |s|
{
  // the port calls max_seq(s[1..]) twice here; bound once with var, since check 4 compiles
  // this and the port's form takes exponential time there
  if |s| == 1
  then s[0]
  else
    var rest := max_seq(s[1..]);
    if s[0] > rest then s[0] else rest
}

ghost function split_scores(a: seq<int>, p: int): seq<int>
  requires |a| >= 2
  requires p >= 2
{
  seq(|a| - 1, i requires 0 <= i < |a| - 1 => split_score(a, i + 1, p))
}

ghost function max_split_score(a: seq<int>, p: int): int
  requires |a| >= 2
  requires p >= 2
{
  max_seq(split_scores(a, p))
}
//== signature
method solve(a: vec<i64>, n: i64, p: i64) returns (result: i64)
  requires n >= 2
  requires p >= 2
  requires |a| == n
  requires forall i: int :: 0 <= i < n ==> a[i] >= 1
  requires forall i: int :: 0 <= i < |a| ==> in_i64(a[i] + sum(a[i + 1..]))
  ensures result >= 0
  ensures result < 2 * p
  ensures result == max_split_score(a, p)
//== solution
lemma split_sum(s: seq<int>, k: int)
  requires 0 <= k <= |s|
  ensures sum(s) == sum(s[..k]) + sum(s[k..])
  decreases k
{
  if k == 0 {
    assert s[..0] == [];
    assert s[0..] == s;
  } else {
    split_sum(s[1..], k - 1);
    assert s[1..][k - 1..] == s[k..];
    assert s[..k][1..] == s[1..][..k - 1];
    assert s[..k][0] == s[0];
  }
}

lemma sum_pos(s: seq<int>)
  requires forall i: int :: 0 <= i < |s| ==> s[i] >= 1
  ensures sum(s) >= 0
  decreases |s|
{
  if |s| > 0 {
    assert forall i: int :: 0 <= i < |s[1..]| ==> s[1..][i] == s[i + 1];
    sum_pos(s[1..]);
  }
}

lemma tmod_le(x: int, p: int)
  requires x >= 0 && p >= 1
  ensures 0 <= tmod(x, p) < p
  ensures tmod(x, p) <= x
{
  assert tmod(x, p) == x % p;
  assert x == p * (x / p) + x % p;
  assert x / p >= 0;
  assert p * (x / p) >= 0;
}

// sum(a) fits in i64: the requires' clause at i = 0, used here alone
lemma sum_fits(a: seq<int>)
  requires |a| >= 1
  requires forall i: int :: 0 <= i < |a| ==> in_i64(a[i] + sum(a[i + 1..]))
  ensures in_i64(sum(a))
{
  assert in_i64(a[0] + sum(a[0 + 1..]));
}

// the score at split sp, from the total and the suffix sum, and its bounds
lemma step_score(a: seq<int>, p: int, sp: int, total: int, right: int)
  requires 0 < sp < |a|
  requires p >= 2
  requires forall i: int :: 0 <= i < |a| ==> a[i] >= 1
  requires total == sum(a)
  requires right == sum(a[sp..])
  ensures 0 <= tmod(total - right, p) <= total - right
  ensures 0 <= tmod(right, p) <= right
  ensures tmod(total - right, p) < p && tmod(right, p) < p
  ensures split_score(a, sp, p) == tmod(total - right, p) + tmod(right, p)
{
  split_sum(a, sp);
  assert forall i: int :: 0 <= i < sp ==> a[..sp][i] == a[i];
  sum_pos(a[..sp]);
  assert forall i: int :: 0 <= i < |a| - sp ==> a[sp..][i] == a[sp + i];
  sum_pos(a[sp..]);
  tmod_le(total - right, p);
  tmod_le(right, p);
}

lemma max_step(sc: seq<int>, k: int)
  requires 0 <= k < |sc| - 1
  ensures max_seq(sc[k..]) == if sc[k] > max_seq(sc[k + 1..]) then sc[k] else max_seq(sc[k + 1..])
{
  assert sc[k..][1..] == sc[k + 1..];
}

method sum_of(a: seq<int>) returns (total: int)
  ensures total == sum(a)
{
  total := 0;
  var i := |a|;
  while i > 0
    invariant 0 <= i <= |a|
    invariant total == sum(a[i..])
    decreases i
  {
    i := i - 1;
    assert a[i..][1..] == a[i + 1..];
    total := a[i] + total;
  }
  assert a[0..] == a;
}

method best_split(a: seq<int>, p: int, total: int) returns (best: int)
  requires |a| >= 2
  requires p >= 2
  requires forall i: int :: 0 <= i < |a| ==> a[i] >= 1
  requires total == sum(a)
  ensures 0 <= best < 2 * p && best <= total
  ensures best == max_split_score(a, p)
{
  ghost var sc := split_scores(a, p);
  var sp := |a| - 1;
  var right := a[sp];
  assert a[sp..][1..] == [];
  assert right == sum(a[sp..]);
  step_score(a, p, sp, total, right);
  best := tmod(total - right, p) + tmod(right, p);
  assert sc[sp - 1] == best;
  assert sc[sp - 1..] == [best];
  while sp > 1
    invariant 1 <= sp < |a|
    invariant right == sum(a[sp..])
    invariant best == max_seq(sc[sp - 1..])
    invariant 0 <= best < 2 * p && best <= total
    decreases sp
  {
    sp := sp - 1;
    assert a[sp..][1..] == a[sp + 1..];
    right := a[sp] + right;
    step_score(a, p, sp, total, right);
    var score := tmod(total - right, p) + tmod(right, p);
    assert sc[sp - 1] == score;
    max_step(sc, sp - 1);
    if score > best {
      best := score;
    }
  }
  assert sc[0..] == sc;
}

method solve(a: vec<i64>, n: i64, p: i64) returns (result: i64)
  requires n >= 2
  requires p >= 2
  requires |a| == n
  requires forall i: int :: 0 <= i < n ==> a[i] >= 1
  requires forall i: int :: 0 <= i < |a| ==> in_i64(a[i] + sum(a[i + 1..]))
  ensures result >= 0
  ensures result < 2 * p
  ensures result == max_split_score(a, p)
{
  var total := sum_of(a);
  sum_fits(a);
  result := best_split(a, p, total);
}
