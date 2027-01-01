//== preamble
ghost function collatz_next(m: int): int
{
  if tmod(m, 2) == 0 then tdiv(m, 2) else 3 * m + 1
}

ghost function collatz(n: int, t: int): int
  requires t >= 0
  decreases t
{
  if t == 0 then n else collatz_next(collatz(n, t - 1))
}
//== signature
method get_odd_collatz(n: i64) returns (sorted_seq: vec<i64>)
  requires n > 1
  requires n <= 10000
  requires exists t: int :: (0 <= t && t <= 300) && collatz(n, t) == 1
  requires forall t: int :: ((0 <= t && t < 300) && tmod(collatz(n, t), 2) != 0) ==> in_i64(3 * collatz(n, t) + 1)
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> sorted_seq[i] <= sorted_seq[j]
  ensures forall i: int :: 0 <= i < |sorted_seq| ==> tmod(sorted_seq[i], 2) != 0
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> sorted_seq[i] < sorted_seq[j]
  ensures forall x: int :: x in sorted_seq ==> (exists t: int :: (0 <= t && t <= 300) && collatz(n, t) == x)
  ensures forall t: int :: ((0 <= t && t <= 300) && collatz(n, t) % 2 != 0) ==> collatz(n, t) in sorted_seq
//== solution
ghost predicate increasing(s: seq<int>)
{
  forall i: int, j: int :: 0 <= i < j < |s| ==> s[i] < s[j]
}

// v's terms are the sequence's terms at ts
ghost predicate traced(n: int, v: seq<int>, ts: seq<int>)
{
  |ts| == |v| && forall k: int :: 0 <= k < |v| ==> (0 <= ts[k] && ts[k] <= 300) && v[k] == collatz(n, ts[k])
}

// r is strictly increasing, holds v's terms and only those, all odd, and every odd term before t
ghost predicate walked(n: int, r: seq<int>, v: seq<int>, ts: seq<int>, t: int)
{
  increasing(r)
  && traced(n, v, ts)
  && (forall x: int :: x in r <==> x in v)
  && (forall x: int :: x in r ==> x >= 1 && x % 2 != 0)
  && (forall u: int :: (0 <= u < t && collatz(n, u) % 2 != 0) ==> collatz(n, u) in r)
}

lemma next_of(m: int)
  requires m >= 1
  ensures collatz_next(m) == if m % 2 == 0 then m / 2 else 3 * m + 1
  ensures collatz_next(m) >= 1
{
  assert tdiv(m, 2) == m / 2;
  assert tmod(m, 2) == m % 2;
}

lemma not_end(n: int, t: int)
  requires exists t1: int :: (0 <= t1 && t1 <= 300) && collatz(n, t1) == 1
  requires 0 <= t
  requires forall u: int :: 0 <= u < t ==> collatz(n, u) != 1
  requires collatz(n, t) != 1
  ensures t < 300
{
  var t1 :| (0 <= t1 && t1 <= 300) && collatz(n, t1) == 1;
  assert !(t1 < t);
  assert t1 != t;
}

lemma push_traced(n: int, v: seq<int>, ts: seq<int>, t: int)
  requires traced(n, v, ts)
  requires 0 <= t <= 300
  ensures traced(n, v + [collatz(n, t)], ts + [t])
{
  var v2, ts2 := v + [collatz(n, t)], ts + [t];
  forall k: int | 0 <= k < |v2|
    ensures (0 <= ts2[k] && ts2[k] <= 300) && v2[k] == collatz(n, ts2[k])
  {
    if k < |v| {
      assert v2[k] == v[k] && ts2[k] == ts[k];
    }
  }
}

lemma step_odd(n: int, r: seq<int>, v: seq<int>, ts: seq<int>, t: int, r2: seq<int>)
  requires 0 <= t <= 300
  requires walked(n, r, v, ts, t)
  requires collatz(n, t) >= 1 && collatz(n, t) % 2 != 0
  requires increasing(r2)
  requires forall x: int :: x in r2 <==> x in r || x == collatz(n, t)
  ensures walked(n, r2, v + [collatz(n, t)], ts + [t], t + 1)
{
  push_traced(n, v, ts, t);
}

lemma step_even(n: int, r: seq<int>, v: seq<int>, ts: seq<int>, t: int)
  requires 0 <= t
  requires walked(n, r, v, ts, t)
  requires collatz(n, t) % 2 == 0
  ensures walked(n, r, v, ts, t + 1)
{
}

// after a 1, the sequence only repeats 4, 2, 1
lemma cycle(n: int, t0: int, u: int)
  requires 0 <= t0 <= u
  requires collatz(n, t0) == 1
  ensures collatz(n, u) == 1 || collatz(n, u) == 2 || collatz(n, u) == 4
  decreases u - t0
{
  if u > t0 {
    cycle(n, t0, u - 1);
    next_of(collatz(n, u - 1));
  }
}

// the walk ended at its first 1, at t, and r2 is r with 1
lemma finish(n: int, r: seq<int>, v: seq<int>, ts: seq<int>, t: int, r2: seq<int>)
  requires 0 <= t <= 300
  requires walked(n, r, v, ts, t)
  requires collatz(n, t) == 1
  requires forall x: int :: x in r2 <==> x in r || x == 1
  ensures traced(n, v + [1], ts + [t])
  ensures forall x: int :: x in r2 ==> x in v + [1]
  ensures forall i: int :: 0 <= i < |r2| ==> tmod(r2[i], 2) != 0
  ensures forall u: int :: ((0 <= u && u <= 300) && collatz(n, u) % 2 != 0) ==> collatz(n, u) in r2
{
  push_traced(n, v, ts, t);
  forall i: int | 0 <= i < |r2|
    ensures tmod(r2[i], 2) != 0
  {
    assert r2[i] in r2;
    assert r2[i] >= 1 && r2[i] % 2 != 0;
    assert tmod(r2[i], 2) == r2[i] % 2;
  }
  forall u: int | (0 <= u && u <= 300) && collatz(n, u) % 2 != 0
    ensures collatz(n, u) in r2
  {
    if u > t {
      cycle(n, t, u);
    }
  }
}

// Dafny checks a method's ensures, and a call's requires, with one more unfolding of collatz than
// its other facts have, so an ensures "exists t :: ... collatz(n, t) == x" isn't met by the same
// fact as known. This lemma's requires, checked at the call, leaves that unfolding of collatz at
// each witness in v's terms, for the method's ensures to find.
lemma witnessed(n: int, v: seq<int>, ts: seq<int>)
  requires |ts| == |v|
  requires forall k: int {:trigger v[k]} :: 0 <= k < |v| ==> (0 <= ts[k] && ts[k] <= 300) && collatz(n, ts[k]) == v[k]
{
}

method insert(r: seq<i64>, m: i64) returns (r2: seq<i64>)
  requires increasing(r)
  ensures increasing(r2)
  ensures forall x: int :: x in r2 <==> x in r || x == m
  ensures |r2| <= |r| + 1
{
  var p := 0;
  while p < |r| && r[p] < m
    invariant 0 <= p <= |r|
    invariant forall i: int :: 0 <= i < p ==> r[i] < m
    decreases |r| - p
  {
    p := p + 1;
  }
  if p < |r| && r[p] == m {
    r2 := r;
  } else {
    assert forall i: int :: p <= i < |r| ==> m < r[i];
    r2 := r[..p] + [m] + r[p..];
    assert r == r[..p] + r[p..];
  }
}

method get_odd_collatz(n: i64) returns (sorted_seq: vec<i64>)
  requires n > 1
  requires n <= 10000
  requires exists t: int :: (0 <= t && t <= 300) && collatz(n, t) == 1
  requires forall t: int :: ((0 <= t && t < 300) && tmod(collatz(n, t), 2) != 0) ==> in_i64(3 * collatz(n, t) + 1)
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> sorted_seq[i] <= sorted_seq[j]
  ensures forall i: int :: 0 <= i < |sorted_seq| ==> tmod(sorted_seq[i], 2) != 0
  ensures forall i: int, j: int :: 0 <= i < j < |sorted_seq| ==> sorted_seq[i] < sorted_seq[j]
  ensures forall x: int :: x in sorted_seq ==> (exists t: int :: (0 <= t && t <= 300) && collatz(n, t) == x)
  ensures forall t: int :: ((0 <= t && t <= 300) && collatz(n, t) % 2 != 0) ==> collatz(n, t) in sorted_seq
{
  // walk the sequence to its first 1, inserting each odd term into r, kept strictly increasing;
  // v and ts record each odd term and where it is
  var r: seq<i64> := [];
  ghost var v: seq<int> := [];
  ghost var ts: seq<int> := [];
  var m: int := n;
  ghost var t: int := 0;
  while m != 1
    invariant 0 <= t <= 300
    invariant m == collatz(n, t)
    invariant m >= 1
    invariant forall u: int :: 0 <= u < t ==> collatz(n, u) != 1
    invariant |r| <= t
    invariant walked(n, r, v, ts, t)
    decreases 300 - t
  {
    not_end(n, t);
    next_of(m);
    assert collatz(n, t + 1) == collatz_next(collatz(n, t));
    if m % 2 != 0 {
      assert tmod(collatz(n, t), 2) != 0;
      assert in_i64(3 * collatz(n, t) + 1);
      var r2 := insert(r, m);
      step_odd(n, r, v, ts, t, r2);
      r, v, ts := r2, v + [m], ts + [t];
      m := 3 * m + 1;
    } else {
      step_even(n, r, v, ts, t);
      m := m / 2;
    }
    t := t + 1;
  }
  var r2 := insert(r, 1);
  finish(n, r, v, ts, t, r2);
  witnessed(n, v + [1], ts + [t]);
  sorted_seq := r2;
}
