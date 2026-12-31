//== preamble
ghost function calculate_acc(gas: seq<int>, cost: seq<int>, start: int, steps: int): int
  requires |gas| == |cost|
  requires |gas| > 0
  requires 0 <= start && start < |gas|
  decreases steps
{
  if steps <= 0
  then 0
  else calculate_acc(gas, cost, start, steps - 1) + gas[((start + (steps - 1)) % |gas|) % |gas|] - cost[((start + (steps - 1)) % |gas|) % |gas|]
}

ghost predicate valid_starting_point(gas: seq<int>, cost: seq<int>, start: int)
  requires |gas| == |cost|
  requires |gas| > 0
{
  (0 <= start && start < |gas|) && (forall i: int {:trigger calculate_acc(gas, cost, start, i + 1)} :: 0 <= i && i < |gas| ==> calculate_acc(gas, cost, start, i + 1) >= 0)
}
//== signature
method can_complete_circuit(gas: vec<i64>, cost: vec<i64>) returns (result: i64)
  requires |gas| == |cost|
  requires |gas| > 0
  requires forall s: int, i: int :: (0 <= s && s < |gas|) && (0 <= i && i < |gas|) ==> in_i64(calculate_acc(gas, cost, s, i) + gas[(s + i) % |gas|])
  requires forall s: int, i: int {:trigger calculate_acc(gas, cost, s, i + 1)} :: (0 <= s && s < |gas|) && (0 <= i && i < |gas|) ==> in_i64(calculate_acc(gas, cost, s, i + 1))
  ensures result >= -1
  ensures result == -1 ==> (forall start: int :: 0 <= start && start < |gas| ==> !valid_starting_point(gas, cost, start))
  ensures result >= 0 ==> ((0 <= result && result < |gas|) && valid_starting_point(gas, cost, result)) && (forall start: int :: 0 <= start && start < result ==> !valid_starting_point(gas, cost, start))
//== solution
lemma mod_small(x: int, p: int)
  requires p > 0
  requires 0 <= x < p
  ensures x % p == x
{
  var d := x / p;
  assert x == p * d + x % p;
  assert 0 <= x % p < p;
  if d >= 1 {
    assert p * d >= p;
  }
  if d <= -1 {
    assert p * d <= -p;
  }
  assert d == 0;
}

lemma mod_wrap(x: int, p: int)
  requires p > 0
  requires p <= x < 2 * p
  ensures x % p == x - p
{
  var d := x / p;
  assert x == p * d + x % p;
  assert 0 <= x % p < p;
  if d >= 2 {
    assert p * d >= 2 * p;
  }
  if d <= 0 {
    assert p * d <= 0;
  }
  assert d == 1;
}

lemma acc_step(gas: seq<int>, cost: seq<int>, s: int, i: int)
  requires |gas| == |cost|
  requires |gas| > 0
  requires 0 <= s < |gas|
  requires i >= 0
  ensures calculate_acc(gas, cost, s, i + 1) == calculate_acc(gas, cost, s, i) + gas[(s + i) % |gas|] - cost[(s + i) % |gas|]
{
  mod_small((s + i) % |gas|, |gas|);
  assert (i + 1) - 1 == i;
}

lemma not_valid(gas: seq<int>, cost: seq<int>, s: int, q: int)
  requires |gas| == |cost|
  requires |gas| > 0
  requires 0 <= s < |gas|
  requires 0 <= q < |gas|
  requires calculate_acc(gas, cost, s, q + 1) < 0
  ensures !valid_starting_point(gas, cost, s)
{
}

method can_complete_circuit(gas: vec<i64>, cost: vec<i64>) returns (result: i64)
  requires |gas| == |cost|
  requires |gas| > 0
  requires forall s: int, i: int :: (0 <= s && s < |gas|) && (0 <= i && i < |gas|) ==> in_i64(calculate_acc(gas, cost, s, i) + gas[(s + i) % |gas|])
  requires forall s: int, i: int {:trigger calculate_acc(gas, cost, s, i + 1)} :: (0 <= s && s < |gas|) && (0 <= i && i < |gas|) ==> in_i64(calculate_acc(gas, cost, s, i + 1))
  ensures result >= -1
  ensures result == -1 ==> (forall start: int :: 0 <= start && start < |gas| ==> !valid_starting_point(gas, cost, start))
  ensures result >= 0 ==> ((0 <= result && result < |gas|) && valid_starting_point(gas, cost, result)) && (forall start: int :: 0 <= start && start < result ==> !valid_starting_point(gas, cost, start))
{
  var n := |gas|;
  var s := 0;
  while s < n
    invariant 0 <= s <= n
    invariant forall t :: 0 <= t < s ==> !valid_starting_point(gas, cost, t)
  {
    var acc := 0;
    var i := 0;
    while i < n && acc >= 0
      invariant 0 <= i <= n
      invariant acc == calculate_acc(gas, cost, s, i)
      invariant forall q :: 1 <= q < i ==> calculate_acc(gas, cost, s, q) >= 0
      decreases n - i
    {
      var j;
      if s + i < n {
        mod_small(s + i, n);
        j := s + i;
      } else {
        mod_wrap(s + i, n);
        j := s + i - n;
      }
      acc_step(gas, cost, s, i);
      acc := acc + gas[j] - cost[j];
      i := i + 1;
    }
    if acc >= 0 {
      assert i == n;
      return s;
    }
    not_valid(gas, cost, s, i - 1);
    s := s + 1;
  }
  return -1;
}
