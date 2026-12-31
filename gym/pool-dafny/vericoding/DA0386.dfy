//== preamble
ghost predicate valid_output(result: seq<int>, n: int)
{
  |result| == n && forall i: int :: 0 <= i && i < |result| ==> result[i] >= 0
}

ghost function compute_state_at(a: seq<int>, m: int, day: int): int
  requires m >= 1
  requires day >= 0
  decreases day
{
  if day == 0 then 0
  else if day > |a| then compute_state_at(a, m, |a|)
  else tmod(compute_state_at(a, m, day - 1) + a[day - 1], m)
}

ghost predicate correct_page_turns(result: seq<int>, a: seq<int>, m: int)
  requires m >= 1
{
  |result| == |a|
  && forall i: int :: 0 <= i && i < |a| ==> result[i] == tdiv(compute_state_at(a, m, i) + a[i], m)
}
//== signature
method solve(a: vec<i64>, n: i64, m: i64) returns (result: vec<i64>)
  requires |a| == n
  requires n >= 1
  requires m >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(compute_state_at(a, m, i) + a[i])
  ensures valid_output(result, n)
  ensures correct_page_turns(result, a, m)
//== solution
lemma mul_sign(m: int, x: int)
  requires m >= 1
  ensures x >= 0 ==> m * x >= x
  ensures x <= 0 ==> m * x <= 0
  decreases m
{
  if m > 1 {
    mul_sign(m - 1, x);
    assert m * x == (m - 1) * x + x;
  }
}

lemma nonneg_div(t: int, m: int)
  requires t >= 0 && m >= 1
  ensures tdiv(t, m) == t / m && 0 <= t / m <= t
  ensures tmod(t, m) == t % m && 0 <= t % m < m
{
  var q, r := t / m, t % m;
  assert t == m * q + r && 0 <= r < m;
  if q < 0 {
    mul_sign(m, q + 1);
    assert m * (q + 1) == m * q + m;
    assert false;
  }
  mul_sign(m, q);
}

method solve(a: vec<i64>, n: i64, m: i64) returns (result: vec<i64>)
  requires |a| == n
  requires n >= 1
  requires m >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> a[i] >= 1
  requires forall i: int :: 0 <= i && i < |a| ==> in_i64(compute_state_at(a, m, i) + a[i])
  ensures valid_output(result, n)
  ensures correct_page_turns(result, a, m)
{
  var r: seq<i64> := [];
  var s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |r| == i
    invariant 0 <= s < m
    invariant s == compute_state_at(a, m, i)
    invariant forall j: int :: 0 <= j < i ==> r[j] == tdiv(compute_state_at(a, m, j) + a[j], m)
    invariant forall j: int :: 0 <= j < i ==> r[j] >= 0
    decreases n - i
  {
    var t := s + a[i];
    assert in_i64(compute_state_at(a, m, i) + a[i]);
    nonneg_div(t, m);
    r := r + [t / m];
    assert compute_state_at(a, m, i + 1) == tmod(compute_state_at(a, m, i) + a[i], m);
    s := t % m;
    i := i + 1;
  }
  result := r;
}
