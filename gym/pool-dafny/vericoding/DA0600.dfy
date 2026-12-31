//== preamble
ghost function count_divisible_in_range(a: int, b: int, x: int): int
  requires (a >= 0 && b >= a) && x > 0
{
  if a == 0 then b / x + 1 else b / x - (a - 1) / x
}
//== signature
method count_divisible(a: i64, b: i64, x: i64) returns (count: i64)
  requires a >= 0
  requires b >= a
  requires x > 0
  requires a == 0 ==> in_i64(tdiv(b, x) + 1)
  ensures count == count_divisible_in_range(a, b, x)
  ensures count >= 0
//== solution
lemma mul_le(u: int, v: int, x: int)
  requires u <= v && x >= 0
  ensures x * u <= x * v
{
  assert x * v - x * u == x * (v - u);
}

lemma div_bounds(p: int, q: int, x: int)
  requires 0 <= p <= q && x > 0
  ensures 0 <= p / x <= q / x <= q
{
  var dp, dq := p / x, q / x;
  assert p == x * dp + p % x && 0 <= p % x < x;
  assert q == x * dq + q % x && 0 <= q % x < x;
  if dp < 0 {
    mul_le(dp, -1, x);
    assert false;
  }
  if dp > dq {
    mul_le(dq + 1, dp, x);
    assert false;
  }
  mul_le(1, x, dq);
}

method count_divisible(a: i64, b: i64, x: i64) returns (count: i64)
  requires a >= 0
  requires b >= a
  requires x > 0
  requires a == 0 ==> in_i64(tdiv(b, x) + 1)
  ensures count == count_divisible_in_range(a, b, x)
  ensures count >= 0
{
  if a == 0 {
    assert tdiv(b, x) == b / x;
    div_bounds(0, b, x);
    count := b / x + 1;
  } else {
    div_bounds(a - 1, b, x);
    count := b / x - (a - 1) / x;
  }
}
