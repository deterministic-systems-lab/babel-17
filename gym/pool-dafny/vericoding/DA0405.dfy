//== preamble
ghost predicate valid_input(n: int, m: int, k: int, emotes: seq<int>)
{
  ((n >= 2 && k >= 1) && (m >= 1 && |emotes| == n))
  && (forall i: int :: (0 <= i && i < |emotes|) ==> emotes[i] >= 1)
}

ghost function max_value(s: seq<int>): int
  requires |s| >= 1
  decreases |s|
{
  if |s| == 1
  then s[0]
  else
    // the port calls max_value(s[1..]) twice here; bound once with var, since check 4 compiles
    // this and the port's form takes exponential time there
    var rest := max_value(s[1..]);
    if s[0] >= rest then s[0] else rest
}

ghost function filter_out(s: seq<int>, val: int, count: int): seq<int>
  requires count >= 0
  requires forall i: int :: (0 <= i && i < |s|) ==> s[i] >= 1
  decreases |s|
{
  if |s| == 0 || count == 0
  then s
  else if s[0] == val
  then filter_out(s[1..], val, count - 1)
  else [s[0]] + filter_out(s[1..], val, count)
}

ghost function second_max_value(s: seq<int>): int
  requires |s| >= 2
  requires forall i: int :: (0 <= i && i < |s|) ==> s[i] >= 1
{
  if |filter_out(s, max_value(s), 1)| > 0
  then max_value(filter_out(s, max_value(s), 1))
  else 1
}

ghost function max_happiness(n: int, m: int, k: int, emotes: seq<int>): int
  requires valid_input(n, m, k, emotes)
{
  ((m % (k + 1)) * max_value(emotes) + max_value(emotes) * ((m / (k + 1)) * k)) + second_max_value(emotes) * (m / (k + 1))
}
//== signature
method solve(emotes: vec<i64>, n: i64, m: i64, k: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |emotes|) ==> emotes[i] >= 1
  requires |emotes| == n
  requires n >= 2
  requires m >= 1
  requires k >= 1
  requires in_i64(k + 1)
  requires in_i64(max_happiness(n, m, k, emotes))
  ensures result >= 0
  ensures result == max_happiness(n, m, k, emotes)
//== solution
lemma filter_len(s: seq<int>, v: int, c: int)
  requires c >= 0
  requires forall i: int :: 0 <= i < |s| ==> s[i] >= 1
  ensures |filter_out(s, v, c)| >= |s| - c
  decreases |s|
{
  if |s| == 0 || c == 0 {
  } else if s[0] == v {
    filter_len(s[1..], v, c - 1);
  } else {
    filter_len(s[1..], v, c);
  }
}

// max_value and second_max_value of x followed by t, from t's
lemma step(t: seq<int>, x: int)
  requires |t| >= 1 && x >= 1
  requires forall i: int :: 0 <= i < |t| ==> t[i] >= 1
  ensures max_value([x] + t) == (if x >= max_value(t) then x else max_value(t))
  ensures second_max_value([x] + t) == (if x >= max_value(t) then max_value(t) else if |t| == 1 then x else if x >= second_max_value(t) then x else second_max_value(t))
{
  var u := [x] + t;
  assert u[1..] == t;
  assert u[0] == x;
  assert forall i: int :: 0 <= i < |u| ==> u[i] >= 1;
  var mm := max_value(u);
  if x >= max_value(t) {
    assert filter_out(u, mm, 1) == filter_out(u[1..], mm, 0);
    assert filter_out(u[1..], mm, 0) == t;
  } else {
    var f := filter_out(t, mm, 1);
    assert filter_out(u, mm, 1) == [x] + f;
    var w := [x] + f;
    assert w[0] == x;
    assert w[1..] == f;
    if |t| == 1 {
      assert f == filter_out(t[1..], mm, 0);
      assert |f| == 0;
    } else {
      filter_len(t, mm, 1);
      assert |f| > 0;
    }
  }
}

lemma happiness_value(n: int, m: int, k: int, emotes: seq<int>, mx: int, sm: int, q: int, r: int)
  requires valid_input(n, m, k, emotes)
  requires mx == max_value(emotes) && sm == second_max_value(emotes)
  requires q == m / (k + 1) && r == m % (k + 1)
  ensures max_happiness(n, m, k, emotes) == (r * mx + mx * (q * k)) + sm * q
{
}

lemma happiness_nonneg(mx: int, sm: int, q: int, r: int, k: int)
  requires mx >= 0 && sm >= 0 && q >= 0 && r >= 0 && k >= 0
  ensures (r * mx + mx * (q * k)) + sm * q >= 0
{
  var a, b, c := r * mx, q * k, sm * q;
  assert a >= 0 && b >= 0 && c >= 0;
  assert mx * b >= 0;
}

// step, at s[i - 1..] = [s[i - 1]] + s[i..]
lemma step_at(s: seq<int>, i: int)
  requires 1 <= i && i <= |s| - 1
  requires forall j: int :: 0 <= j < |s| ==> s[j] >= 1
  ensures max_value(s[i - 1..]) == (if s[i - 1] >= max_value(s[i..]) then s[i - 1] else max_value(s[i..]))
  ensures second_max_value(s[i - 1..]) == (if s[i - 1] >= max_value(s[i..]) then max_value(s[i..]) else if |s| - i == 1 then s[i - 1] else if s[i - 1] >= second_max_value(s[i..]) then s[i - 1] else second_max_value(s[i..]))
{
  assert s[i - 1..] == [s[i - 1]] + s[i..];
  step(s[i..], s[i - 1]);
}

// max_value and second_max_value, from the last two emotes back to the first
method maxes(emotes: seq<int>) returns (mx: int, sm: int)
  requires |emotes| >= 2
  requires forall i: int :: 0 <= i < |emotes| ==> emotes[i] >= 1
  ensures mx >= 1 && sm >= 1
  ensures mx == max_value(emotes)
  ensures sm == second_max_value(emotes)
{
  var n := |emotes|;
  var x0 := emotes[n - 2];
  var x1 := emotes[n - 1];
  assert emotes[n - 1..] == [x1];
  assert max_value(emotes[n - 1..]) == x1;
  step_at(emotes, n - 1);
  mx := x1;
  sm := x0;
  if x0 >= x1 {
    mx := x0;
    sm := x1;
  }
  var i := n - 2;
  while i > 0
    invariant 0 <= i <= n - 2
    invariant mx >= 1 && sm >= 1
    invariant mx == max_value(emotes[i..])
    invariant sm == second_max_value(emotes[i..])
    decreases i
  {
    var x := emotes[i - 1];
    step_at(emotes, i);
    if x >= mx {
      sm := mx;
      mx := x;
    } else if x > sm {
      sm := x;
    }
    i := i - 1;
  }
  assert emotes[0..] == emotes;
}

method solve(emotes: vec<i64>, n: i64, m: i64, k: i64) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |emotes|) ==> emotes[i] >= 1
  requires |emotes| == n
  requires n >= 2
  requires m >= 1
  requires k >= 1
  requires in_i64(k + 1)
  requires in_i64(max_happiness(n, m, k, emotes))
  ensures result >= 0
  ensures result == max_happiness(n, m, k, emotes)
{
  var mx, sm := maxes(emotes);
  var q := m / (k + 1);
  var r := m % (k + 1);
  happiness_value(n, m, k, emotes, mx, sm, q, r);
  happiness_nonneg(mx, sm, q, r, k);
  result := (r * mx + mx * (q * k)) + sm * q;
}
