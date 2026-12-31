//== preamble
ghost function min(x: int, y: int): int
{
  if x <= y then x else y
}

ghost function box_capacity(num_boxes: int, k: int, b: int, v: int): int
  requires num_boxes >= 0
{
  v * (num_boxes + min(b, (k - 1) * num_boxes))
}

ghost predicate can_store_nuts(num_boxes: int, k: int, a: int, b: int, v: int)
  requires num_boxes >= 0
{
  a <= box_capacity(num_boxes, k, b, v)
}

ghost predicate is_minimal_solution(result: int, k: int, a: int, b: int, v: int)
  requires result >= 1
{
  can_store_nuts(result, k, a, b, v) && (result == 1 || !can_store_nuts(result - 1, k, a, b, v))
}
//== signature
method solve(k: i64, a: i64, b: i64, v: i64) returns (result: i64)
  requires 2 <= k
  requires k <= 1000
  requires 1 <= a
  requires a <= 1000
  requires 1 <= b
  requires b <= 1000
  requires 1 <= v
  requires v <= 1000
  ensures result >= 1
  ensures result <= 1009
  ensures is_minimal_solution(result, k, a, b, v)
  ensures exists i: int :: ((((1 <= i && i <= 1009) && can_store_nuts(i, k, a, b, v)) && result == i) && (forall j: int :: (1 <= j && j < i) ==> !can_store_nuts(j, k, a, b, v)))
//== solution
lemma mul_ge(v: int, x: int)
  requires v >= 1 && x >= 0
  ensures v * x >= x
{
  assert v * x == (v - 1) * x + x;
  assert (v - 1) * x >= 0;
}

method solve(k: i64, a: i64, b: i64, v: i64) returns (result: i64)
  requires 2 <= k
  requires k <= 1000
  requires 1 <= a
  requires a <= 1000
  requires 1 <= b
  requires b <= 1000
  requires 1 <= v
  requires v <= 1000
  ensures result >= 1
  ensures result <= 1009
  ensures is_minimal_solution(result, k, a, b, v)
  ensures exists i: int :: ((((1 <= i && i <= 1009) && can_store_nuts(i, k, a, b, v)) && result == i) && (forall j: int :: (1 <= j && j < i) ==> !can_store_nuts(j, k, a, b, v)))
{
  var i: int := 1;
  while i < a
    invariant 1 <= i && i <= a
    invariant forall j: int :: (1 <= j && j < i) ==> !can_store_nuts(j, k, a, b, v)
    decreases a - i
  {
    var t := (k - 1) * i;
    var s := if b <= t then b else t;
    var c := v * (i + s);
    assert c == box_capacity(i, k, b, v);
    if a <= c {
      assert can_store_nuts(i, k, a, b, v);
      assert is_minimal_solution(i, k, a, b, v);
      return i;
    }
    i := i + 1;
  }
  var t := (k - 1) * i;
  assert t >= 0 by {
    mul_ge(k - 1, i);
  }
  mul_ge(v, i + min(b, t));
  assert can_store_nuts(i, k, a, b, v);
  assert is_minimal_solution(i, k, a, b, v);
  result := i;
}
