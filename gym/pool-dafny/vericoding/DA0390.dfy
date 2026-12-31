//== preamble
ghost function participant_count_helper(a: seq<int>, s: int, f: int, n: int, start: int, i: int): int
  requires |a| == n && n >= 1
  requires s >= 1 && (f > s && f <= n)
  requires 1 <= start && start <= n
  requires 0 <= i && i <= n
  decreases n - i
{
  if i >= n
  then 0
  else (if s <= (start + i - 1) % n + 1 && (start + i - 1) % n + 1 < f then a[i] else 0)
       + participant_count_helper(a, s, f, n, start, i + 1)
}

ghost function participant_count(a: seq<int>, s: int, f: int, n: int, start: int): int
  requires |a| == n && n >= 1
  requires s >= 1 && (f > s && f <= n)
  requires 1 <= start && start <= n
{
  participant_count_helper(a, s, f, n, start, 0)
}

ghost function suffix_sum(a: seq<int>, i: int): int
  requires 0 <= i && i <= |a|
  decreases |a| - i
{
  if i >= |a| then 0 else a[i] + suffix_sum(a, i + 1)
}
//== signature
method solve(a: vec<i64>, n: i64, s: i64, f: i64) returns (result: i64)
  requires n >= 2
  requires |a| == n
  requires s >= 1
  requires f > s
  requires f <= n
  requires forall i: int :: 0 <= i < n ==> a[i] >= 1
  requires forall i: int :: 0 <= i < n ==> in_i64(a[i] + suffix_sum(a, i + 1))
  ensures 1 <= result
  ensures result <= n
  ensures forall start: int :: 1 <= start <= n ==> participant_count(a, s, f, n, result) >= participant_count(a, s, f, n, start)
  ensures forall start: int :: (1 <= start <= n && participant_count(a, s, f, n, start) == participant_count(a, s, f, n, result)) ==> result <= start
//== solution
method count_at(a: seq<int>, n: int, s: int, f: int, start: int) returns (c: int)
  requires |a| == n && n >= 1
  requires s >= 1 && f > s && f <= n
  requires 1 <= start <= n
  ensures c == participant_count(a, s, f, n, start)
{
  c := 0;
  var i := n;
  while i > 0
    invariant 0 <= i <= n
    invariant c == participant_count_helper(a, s, f, n, start, i)
    decreases i
  {
    i := i - 1;
    var h := (start + i - 1) % n + 1;
    if s <= h && h < f {
      c := a[i] + c;
    }
  }
}

method solve(a: vec<i64>, n: i64, s: i64, f: i64) returns (result: i64)
  requires n >= 2
  requires |a| == n
  requires s >= 1
  requires f > s
  requires f <= n
  requires forall i: int :: 0 <= i < n ==> a[i] >= 1
  requires forall i: int :: 0 <= i < n ==> in_i64(a[i] + suffix_sum(a, i + 1))
  ensures 1 <= result
  ensures result <= n
  ensures forall start: int :: 1 <= start <= n ==> participant_count(a, s, f, n, result) >= participant_count(a, s, f, n, start)
  ensures forall start: int :: (1 <= start <= n && participant_count(a, s, f, n, start) == participant_count(a, s, f, n, result)) ==> result <= start
{
  var best: int := 1;
  var best_count := count_at(a, n, s, f, 1);
  var t: int := 1;
  while t < n
    invariant 1 <= t <= n
    invariant 1 <= best <= t
    invariant best_count == participant_count(a, s, f, n, best)
    invariant forall u: int :: 1 <= u <= t ==> best_count >= participant_count(a, s, f, n, u)
    invariant forall u: int :: (1 <= u <= t && participant_count(a, s, f, n, u) == best_count) ==> best <= u
    decreases n - t
  {
    var st := t + 1;
    var c := count_at(a, n, s, f, st);
    if c > best_count {
      best := st;
      best_count := c;
    }
    t := st;
  }
  result := best;
}
