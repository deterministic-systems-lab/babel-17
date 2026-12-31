//== preamble
ghost function power(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}

ghost function sum_with_decreasing_powers(n: int, start_power: int): int
  requires n >= 1
  decreases n
{
  if n == 1
  then start_power
  else if start_power == 1
  then start_power + sum_with_decreasing_powers(n - 1, 1)
  else start_power + sum_with_decreasing_powers(n - 1, tdiv(start_power, 2))
}

ghost function sum_doubling_from(n: int, p: int, max_power: int): int
  requires n >= 1
  decreases n
{
  if n == 1
  then p
  else if p >= max_power
  then p + sum_doubling_from(n - 1, p, max_power)
  else p + sum_doubling_from(n - 1, p * 2, max_power)
}

ghost function sum_with_increasing_powers(n: int, max_power: int): int
  requires n >= 1
{
  sum_doubling_from(n, 1, max_power)
}

ghost function min_sum_calculation(n: int, l: int): int
  requires n >= 1
  requires l >= 1
{
  sum_with_decreasing_powers(n, power(2, l - 1))
}

ghost function max_sum_calculation(n: int, r: int): int
  requires n >= 1
  requires r >= 1
{
  sum_with_increasing_powers(n, power(2, r - 1))
}
//== signature
method solve(n: i64, l: i64, r: i64) returns (min_sum: i64, max_sum: i64)
  requires n >= 1
  requires n <= 998
  requires l >= 1
  requires r >= l
  requires r <= n
  requires r <= 20
  ensures min_sum > 0
  ensures max_sum > 0
  ensures min_sum <= max_sum
  ensures min_sum == min_sum_calculation(n, l)
  ensures max_sum == max_sum_calculation(n, r)
//== solution
lemma pow_pos(k: int)
  requires k >= 0
  ensures power(2, k) >= 1
  decreases k
{
  if k > 0 {
    pow_pos(k - 1);
  }
}

lemma pow_mono(a: int, b: int)
  requires 0 <= a <= b
  ensures power(2, a) <= power(2, b)
  decreases b - a
{
  if a < b {
    pow_mono(a, b - 1);
    pow_pos(b - 1);
    assert power(2, b) == 2 * power(2, b - 1);
  }
}

lemma pow_minus(a: int, b: int)
  requires 0 <= a <= b
  ensures power(2, a) - a <= power(2, b) - b
  decreases b - a
{
  if a < b {
    pow_minus(a, b - 1);
    pow_pos(b - 1);
    assert power(2, b) == 2 * power(2, b - 1);
  }
}

lemma pow_19()
  ensures power(2, 19) == 524288
{
  assert power(2, 0) == 1;
  assert power(2, 1) == 2;
  assert power(2, 2) == 4;
  assert power(2, 3) == 8;
  assert power(2, 4) == 16;
  assert power(2, 5) == 32;
  assert power(2, 6) == 64;
  assert power(2, 7) == 128;
  assert power(2, 8) == 256;
  assert power(2, 9) == 512;
  assert power(2, 10) == 1024;
  assert power(2, 11) == 2048;
  assert power(2, 12) == 4096;
  assert power(2, 13) == 8192;
  assert power(2, 14) == 16384;
  assert power(2, 15) == 32768;
  assert power(2, 16) == 65536;
  assert power(2, 17) == 131072;
  assert power(2, 18) == 262144;
  assert power(2, 19) == 524288;
}

lemma mul_le(a: int, b: int, c: int)
  requires 0 <= a <= b && 0 <= c
  ensures 0 <= a * c <= b * c
{
}

lemma prod_range(x: int, y: int)
  requires 0 <= x <= 997 && 1 <= y <= 524288
  ensures x <= x * y <= 522715136
{
  mul_le(1, y, x);
  mul_le(x, 997, y);
  mul_le(y, 524288, 997);
}

lemma dec_ones(k: int)
  requires k >= 1
  ensures sum_with_decreasing_powers(k, 1) == k
  decreases k
{
  if k > 1 {
    dec_ones(k - 1);
  }
}

lemma dec_closed(k: int, e: int)
  requires e >= 0 && k >= e + 1
  ensures sum_with_decreasing_powers(k, power(2, e)) == power(2, e + 1) - 1 + (k - (e + 1))
  decreases e
{
  pow_pos(e);
  assert power(2, e + 1) == 2 * power(2, e);
  if e == 0 {
    assert power(2, 0) == 1;
    dec_ones(k);
  } else {
    pow_pos(e - 1);
    assert power(2, e) == 2 * power(2, e - 1);
    assert tdiv(power(2, e), 2) == power(2, e - 1);
    dec_closed(k - 1, e - 1);
    assert sum_with_decreasing_powers(k, power(2, e))
           == power(2, e) + sum_with_decreasing_powers(k - 1, tdiv(power(2, e), 2));
  }
}

lemma dbl_const(k: int, m: int)
  requires k >= 1 && m >= 1
  ensures sum_doubling_from(k, m, m) == k * m
  decreases k
{
  if k > 1 {
    dbl_const(k - 1, m);
    assert sum_doubling_from(k, m, m) == m + sum_doubling_from(k - 1, m, m);
    assert k * m == (k - 1) * m + m;
  }
}

lemma inc_closed(k: int, i: int, e: int)
  requires 0 <= i <= e && k >= e - i + 1
  ensures sum_doubling_from(k, power(2, i), power(2, e))
          == power(2, e + 1) - power(2, i) + (k - (e - i + 1)) * power(2, e)
  decreases e - i
{
  pow_pos(i);
  pow_pos(e);
  assert power(2, e + 1) == 2 * power(2, e);
  if i == e {
    dbl_const(k, power(2, e));
    assert k * power(2, e) == (k - 1) * power(2, e) + power(2, e);
  } else {
    pow_mono(i + 1, e);
    assert power(2, i + 1) == 2 * power(2, i);
    inc_closed(k - 1, i + 1, e);
    assert sum_doubling_from(k, power(2, i), power(2, e))
           == power(2, i) + sum_doubling_from(k - 1, power(2, i) * 2, power(2, e));
  }
}

method solve(n: i64, l: i64, r: i64) returns (min_sum: i64, max_sum: i64)
  requires n >= 1
  requires n <= 998
  requires l >= 1
  requires r >= l
  requires r <= n
  requires r <= 20
  ensures min_sum > 0
  ensures max_sum > 0
  ensures min_sum <= max_sum
  ensures min_sum == min_sum_calculation(n, l)
  ensures max_sum == max_sum_calculation(n, r)
{
  pow_19();
  var p: int := 1;
  var i: int := 1;
  while i < l
    invariant 1 <= i <= l
    invariant p == power(2, i - 1)
    decreases l - i
  {
    p := 2 * p;
    i := i + 1;
  }
  var pl := p;
  while i < r
    invariant l <= i <= r
    invariant p == power(2, i - 1)
    decreases r - i
  {
    p := 2 * p;
    i := i + 1;
  }
  var pr := p;
  pow_pos(l - 1);
  pow_mono(r - 1, 19);
  assert power(2, l) == 2 * pl;
  assert power(2, r) == 2 * pr;
  dec_closed(n, l - 1);
  assert min_sum_calculation(n, l) == 2 * pl - 1 + (n - l);
  inc_closed(n, 0, r - 1);
  assert power(2, 0) == 1;
  prod_range(n - r, pr);
  assert (n - (r - 1 - 0 + 1)) * power(2, r - 1) == (n - r) * pr;
  assert max_sum_calculation(n, r) == 2 * pr - 1 + (n - r) * pr;
  pow_minus(l, r);
  min_sum := 2 * pl - 1 + (n - l);
  max_sum := 2 * pr - 1 + (n - r) * pr;
}
