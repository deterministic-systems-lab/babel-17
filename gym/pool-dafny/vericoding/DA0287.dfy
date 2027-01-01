//== preamble
ghost function sheets_per_person(n: int, s: int): int
  requires s >= 1
{
  tdiv(n + s - 1, s)
}

ghost function total_sheets_needed(k: int, n: int, s: int): int
  requires s >= 1
{
  k * sheets_per_person(n, s)
}

ghost function min_packs_needed(k: int, n: int, s: int, p: int): int
  requires s >= 1 && p >= 1
{
  tdiv(total_sheets_needed(k, n, s) + p - 1, p)
}

ghost predicate correct_result(result: int, k: int, n: int, s: int, p: int)
  requires s >= 1 && p >= 1
{
  (result == min_packs_needed(k, n, s, p) && result * p >= total_sheets_needed(k, n, s))
  && (result - 1) * p < total_sheets_needed(k, n, s)
}
//== signature
method solve(k: i64, n: i64, s: i64, p: i64) returns (result: i64)
  requires k >= 1
  requires k <= 10000
  requires n >= 1
  requires n <= 10000
  requires s >= 1
  requires s <= 10000
  requires p >= 1
  requires p <= 10000
  ensures result >= 1
  ensures correct_result(result, k, n, s, p)
//== solution
lemma mul_mono(b: int, x: int, y: int)
  requires b >= 0 && x <= y
  ensures b * x <= b * y
{
  assert b * y - b * x == b * (y - x);
}

// For a >= 0 and b >= 1, q = (a + b - 1) / b is the ceiling of a / b.
lemma ceil_div(a: int, b: int)
  requires a >= 0 && b >= 1
  ensures tdiv(a + b - 1, b) == (a + b - 1) / b
  ensures (a + b - 1) / b * b >= a
  ensures ((a + b - 1) / b - 1) * b < a
  ensures a >= 1 ==> (a + b - 1) / b >= 1
  ensures (a + b - 1) / b <= a
{
  var q, r := (a + b - 1) / b, (a + b - 1) % b;
  assert a + b - 1 == b * q + r && 0 <= r < b;
  assert q * b == b * q;
  assert (q - 1) * b == b * q - b;
  if a >= 1 && q <= 0 {
    mul_mono(b, q, 0);
  }
  if q > a {
    mul_mono(b, a + 1, q);
    assert b * (a + 1) == b * a + b;
    mul_mono(a, 1, b);
    assert a * b == b * a;
  }
}

lemma product_bound(k: int, per: int)
  requires 1 <= k <= 10000 && 1 <= per <= 10000
  ensures 1 <= k * per <= 100000000
{
  assert k * per <= 10000 * per;
  assert 10000 * per <= 10000 * 10000;
}

method solve(k: i64, n: i64, s: i64, p: i64) returns (result: i64)
  requires k >= 1
  requires k <= 10000
  requires n >= 1
  requires n <= 10000
  requires s >= 1
  requires s <= 10000
  requires p >= 1
  requires p <= 10000
  ensures result >= 1
  ensures correct_result(result, k, n, s, p)
{
  ceil_div(n, s);
  var per := (n + s - 1) / s;
  assert per == sheets_per_person(n, s);
  product_bound(k, per);
  var total := k * per;
  assert total == total_sheets_needed(k, n, s);
  ceil_div(total, p);
  result := (total + p - 1) / p;
  assert result == min_packs_needed(k, n, s, p);
}
