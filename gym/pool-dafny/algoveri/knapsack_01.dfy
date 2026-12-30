//== preamble
ghost function total_weight(selected: seq<bool>, weights: seq<int>): int
  requires |selected| <= |weights|
  decreases |selected|
{
  if |selected| == 0 then
    0
  else
    (if selected[0] then weights[0] else 0) + total_weight(selected[1..], weights[1..])
}

ghost function total_value(selected: seq<bool>, values: seq<int>): int
  requires |selected| <= |values|
  decreases |selected|
{
  if |selected| == 0 then
    0
  else
    (if selected[0] then values[0] else 0) + total_value(selected[1..], values[1..])
}

ghost predicate is_valid_strategy(selected: seq<bool>, weights: seq<int>, capacity: int)
{
  |selected| == |weights| && total_weight(selected, weights) <= capacity
}
//== signature
method solve_knapsack_01(weights: vec<i64>, values: vec<i64>, capacity: i64) returns (max_val: i64)
  requires |weights| == |values|
  requires |weights| <= 100
  requires 0 <= capacity <= 1000
  requires forall i: int :: 0 <= i < |weights| ==> 0 <= weights[i] <= 1000
  requires forall i: int :: 0 <= i < |values| ==> 0 <= values[i] <= 1000
  ensures max_val >= 0
  ensures forall selected: seq<bool> :: is_valid_strategy(selected, weights, capacity) ==> total_value(selected, values) <= max_val
  ensures exists selected: seq<bool> :: is_valid_strategy(selected, weights, capacity) && total_value(selected, values) == max_val
//== solution
ghost function best(ws: seq<int>, vs: seq<int>, c: int): int
  requires |ws| <= |vs|
  decreases |ws|
{
  if |ws| == 0 then
    0
  else if ws[0] <= c then
    (if best(ws[1..], vs[1..], c) > vs[0] + best(ws[1..], vs[1..], c - ws[0])
     then best(ws[1..], vs[1..], c)
     else vs[0] + best(ws[1..], vs[1..], c - ws[0]))
  else
    best(ws[1..], vs[1..], c)
}

ghost function pick(ws: seq<int>, vs: seq<int>, c: int): seq<bool>
  requires |ws| <= |vs|
  decreases |ws|
{
  if |ws| == 0 then
    []
  else if ws[0] <= c && vs[0] + best(ws[1..], vs[1..], c - ws[0]) > best(ws[1..], vs[1..], c) then
    [true] + pick(ws[1..], vs[1..], c - ws[0])
  else
    [false] + pick(ws[1..], vs[1..], c)
}

lemma best_step(ws: seq<int>, vs: seq<int>, i: int, c: int)
  requires |ws| == |vs|
  requires 0 <= i < |ws|
  ensures best(ws[i..], vs[i..], c)
    == if ws[i] <= c then
         (if best(ws[i + 1..], vs[i + 1..], c) > vs[i] + best(ws[i + 1..], vs[i + 1..], c - ws[i])
          then best(ws[i + 1..], vs[i + 1..], c)
          else vs[i] + best(ws[i + 1..], vs[i + 1..], c - ws[i]))
       else best(ws[i + 1..], vs[i + 1..], c)
{
  assert ws[i..][1..] == ws[i + 1..];
  assert vs[i..][1..] == vs[i + 1..];
}

lemma tw_nonneg(sel: seq<bool>, ws: seq<int>)
  requires |sel| <= |ws|
  requires forall k: int :: 0 <= k < |ws| ==> 0 <= ws[k]
  ensures total_weight(sel, ws) >= 0
  decreases |sel|
{
  if |sel| > 0 {
    tw_nonneg(sel[1..], ws[1..]);
  }
}

lemma upper(sel: seq<bool>, ws: seq<int>, vs: seq<int>, c: int)
  requires |sel| == |ws| == |vs|
  requires forall k: int :: 0 <= k < |ws| ==> 0 <= ws[k]
  requires total_weight(sel, ws) <= c
  ensures total_value(sel, vs) <= best(ws, vs, c)
  decreases |sel|
{
  if |sel| > 0 {
    tw_nonneg(sel[1..], ws[1..]);
    if sel[0] {
      upper(sel[1..], ws[1..], vs[1..], c - ws[0]);
    } else {
      upper(sel[1..], ws[1..], vs[1..], c);
    }
  }
}

lemma attain(ws: seq<int>, vs: seq<int>, c: int)
  requires |ws| == |vs|
  requires c >= 0
  ensures |pick(ws, vs, c)| == |ws|
  ensures total_weight(pick(ws, vs, c), ws) <= c
  ensures total_value(pick(ws, vs, c), vs) == best(ws, vs, c)
  decreases |ws|
{
  if |ws| > 0 {
    var s := pick(ws, vs, c);
    if ws[0] <= c && vs[0] + best(ws[1..], vs[1..], c - ws[0]) > best(ws[1..], vs[1..], c) {
      attain(ws[1..], vs[1..], c - ws[0]);
      assert s[1..] == pick(ws[1..], vs[1..], c - ws[0]);
    } else {
      attain(ws[1..], vs[1..], c);
      assert s[1..] == pick(ws[1..], vs[1..], c);
    }
  }
}

method solve_knapsack_01(weights: vec<i64>, values: vec<i64>, capacity: i64) returns (max_val: i64)
  requires |weights| == |values|
  requires |weights| <= 100
  requires 0 <= capacity <= 1000
  requires forall i: int :: 0 <= i < |weights| ==> 0 <= weights[i] <= 1000
  requires forall i: int :: 0 <= i < |values| ==> 0 <= values[i] <= 1000
  ensures max_val >= 0
  ensures forall selected: seq<bool> :: is_valid_strategy(selected, weights, capacity) ==> total_value(selected, values) <= max_val
  ensures exists selected: seq<bool> :: is_valid_strategy(selected, weights, capacity) && total_value(selected, values) == max_val
{
  var n := |weights|;
  var prev: seq<int> := seq(capacity + 1, z => 0);
  var i := n;
  while i > 0
    invariant 0 <= i <= n
    invariant |prev| == capacity + 1
    invariant forall k: int :: 0 <= k <= capacity ==> prev[k] == best(weights[i..], values[i..], k)
    invariant forall k: int :: 0 <= k <= capacity ==> 0 <= prev[k] <= 1000 * (n - i)
    decreases i
  {
    var j := i - 1;
    var w := weights[j];
    var v := values[j];
    forall x: int
      ensures best(weights[j..], values[j..], x)
        == if weights[j] <= x then
             (if best(weights[j + 1..], values[j + 1..], x) > values[j] + best(weights[j + 1..], values[j + 1..], x - weights[j])
              then best(weights[j + 1..], values[j + 1..], x)
              else values[j] + best(weights[j + 1..], values[j + 1..], x - weights[j]))
           else best(weights[j + 1..], values[j + 1..], x)
    {
      best_step(weights, values, j, x);
    }
    prev := seq(capacity + 1, y requires 0 <= y <= capacity =>
      if w <= y && v + prev[y - w] > prev[y] then v + prev[y - w] else prev[y]);
    i := j;
  }
  assert weights[0..] == weights;
  assert values[0..] == values;
  forall sel: seq<bool> | is_valid_strategy(sel, weights, capacity)
    ensures total_value(sel, values) <= prev[capacity]
  {
    upper(sel, weights, values, capacity);
  }
  attain(weights, values, capacity);
  assert is_valid_strategy(pick(weights, values, capacity), weights, capacity);
  max_val := prev[capacity];
}
