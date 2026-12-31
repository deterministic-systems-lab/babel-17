//== preamble
ghost function f(x: int, y: int): int
  requires x >= 0 && y >= 0
{
  (x * (x + 1) * (y + 1) + y * (y + 1) * (x + 1)) / 2
}

ghost predicate valid_rectangle_corner(k: int, m: int, b: int)
{
  0 <= k && k <= b
}

ghost function rectangle_value(k: int, m: int, b: int): int
  requires valid_rectangle_corner(k, m, b)
  requires m >= 1
{
  f(k * m, b - k)
}
//== signature
method solve(m: i64, b: i64) returns (result: i64)
  requires m >= 1
  requires m <= 1000
  requires b >= 1
  requires b <= 10000
  ensures result >= -1
  ensures forall k: int :: (0 <= k && k <= b) && valid_rectangle_corner(k, m, b) ==> result >= rectangle_value(k, m, b)
  ensures exists k: int :: (0 <= k && k <= b) && valid_rectangle_corner(k, m, b) && result == rectangle_value(k, m, b)
//== solution
lemma mul_le(a: int, x: int, c: int, y: int)
  requires 0 <= a <= x
  requires 0 <= c <= y
  ensures 0 <= a * c <= x * y
{
  assert (x - a) * c >= 0;
  assert x * (y - c) >= 0;
}

lemma rect_bound(k: int, m: int, b: int)
  requires 1 <= m <= 1000
  requires 1 <= b <= 10000
  requires 0 <= k <= b
  ensures 0 <= rectangle_value(k, m, b) <= 1100000000000000000
{
  mul_le(k, 10000, m, 1000);
  var x, y := k * m, b - k;
  mul_le(x, 10000000, x + 1, 10000001);
  mul_le(x * (x + 1), 100000010000000, y + 1, 10001);
  mul_le(y, 10000, y + 1, 10001);
  mul_le(y * (y + 1), 100010000, x + 1, 10000001);
  assert rectangle_value(k, m, b) == (x * (x + 1) * (y + 1) + y * (y + 1) * (x + 1)) / 2;
}

method solve(m: i64, b: i64) returns (result: i64)
  requires m >= 1
  requires m <= 1000
  requires b >= 1
  requires b <= 10000
  ensures result >= -1
  ensures forall k: int :: (0 <= k && k <= b) && valid_rectangle_corner(k, m, b) ==> result >= rectangle_value(k, m, b)
  ensures exists k: int :: (0 <= k && k <= b) && valid_rectangle_corner(k, m, b) && result == rectangle_value(k, m, b)
{
  var best := (b * (b + 1)) / 2;
  assert best == rectangle_value(0, m, b);
  ghost var bk := 0;
  var k := 1;
  while k <= b
    invariant 1 <= k <= b + 1
    invariant 0 <= bk < k
    invariant best == rectangle_value(bk, m, b)
    invariant forall j: int :: 0 <= j < k ==> best >= rectangle_value(j, m, b)
    decreases b + 1 - k
  {
    var x, y := k * m, b - k;
    var v := (x * (x + 1) * (y + 1) + y * (y + 1) * (x + 1)) / 2;
    assert v == rectangle_value(k, m, b);
    if v > best {
      best, bk := v, k;
    }
    k := k + 1;
  }
  rect_bound(bk, m, b);
  result := best;
}
