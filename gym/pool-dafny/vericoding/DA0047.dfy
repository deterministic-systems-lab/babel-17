//== preamble
ghost function abs(x: int): int
{
  if x >= 0 then x else -x
}

ghost function max(a: int, b: int): int
{
  if a >= b then a else b
}

ghost function sum_costs(sticks: seq<int>, t: int, index: int): int
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  requires 1 <= t && t <= 99
  requires 0 <= index && index <= |sticks|
  decreases |sticks| - index
{
  if index == |sticks|
  then 0
  else max(0, abs(t - sticks[index]) - 1) + sum_costs(sticks, t, index + 1)
}

ghost function cost_for_t(sticks: seq<int>, t: int): int
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  requires 1 <= t && t <= 99
{
  sum_costs(sticks, t, 0)
}

ghost predicate is_optimal_t(sticks: seq<int>, t: int)
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  requires 1 <= t && t <= 99
{
  forall other_t: int :: 1 <= other_t && other_t <= 99 ==> cost_for_t(sticks, t) <= cost_for_t(sticks, other_t)
}
//== signature
method find_optimal_t(sticks: vec<i64>, n: i64) returns (t: i64, min_cost: i64)
  requires |sticks| == n
  requires 1 <= n
  requires n <= 1000
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  ensures 1 <= t
  ensures t <= 99
  ensures min_cost >= 0
  ensures min_cost == cost_for_t(sticks, t)
  ensures is_optimal_t(sticks, t)
//== solution
method cost(sticks: seq<int>, t: int) returns (c: int)
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  requires 1 <= t && t <= 99
  ensures c == cost_for_t(sticks, t)
  ensures 0 <= c <= 98 * |sticks|
{
  c := 0;
  var i := |sticks|;
  while i > 0
    invariant 0 <= i <= |sticks|
    invariant c == sum_costs(sticks, t, i)
    invariant 0 <= c <= 98 * (|sticks| - i)
    decreases i
  {
    i := i - 1;
    var s := sticks[i];
    var d := if t >= s then t - s else s - t;
    if d > 1 {
      c := c + (d - 1);
    }
  }
}

method find_optimal_t(sticks: vec<i64>, n: i64) returns (t: i64, min_cost: i64)
  requires |sticks| == n
  requires 1 <= n
  requires n <= 1000
  requires forall i: int :: 0 <= i < |sticks| ==> 1 <= sticks[i] && sticks[i] <= 100
  ensures 1 <= t
  ensures t <= 99
  ensures min_cost >= 0
  ensures min_cost == cost_for_t(sticks, t)
  ensures is_optimal_t(sticks, t)
{
  var best := 1;
  var best_cost := cost(sticks, 1);
  var u := 2;
  while u <= 99
    invariant 2 <= u <= 100
    invariant 1 <= best <= 99
    invariant best_cost == cost_for_t(sticks, best) && 0 <= best_cost <= 98 * |sticks|
    invariant forall o: int :: 1 <= o < u ==> cost_for_t(sticks, best) <= cost_for_t(sticks, o)
    decreases 100 - u
  {
    var cu := cost(sticks, u);
    if cu < best_cost {
      best := u;
      best_cost := cu;
    }
    u := u + 1;
  }
  t := best;
  min_cost := best_cost;
}
