//== preamble
ghost predicate valid_output(n: int, result: int)
{
  (result >= 0 && result >= n - 1) && result <= (n * (n - 1)) / 2
}

ghost function isqrt_helper(n: int, low: int, high: int): int
  requires 0 <= low && low < high
  requires low * low <= n
  requires high * high > n
  decreases high - low
{
  if high - low <= 1
  then low
  else if ((low + high) / 2) * ((low + high) / 2) <= n
  then isqrt_helper(n, (low + high) / 2, high)
  else isqrt_helper(n, low, (low + high) / 2)
}

lemma half_above(m: int)
  requires m >= 4
  ensures (m / 2 + 1) * (m / 2 + 1) > m
{
  var h := m / 2;
  assert m <= 2 * h + 1;
  assert h >= 2;
  assert h * h >= 2 * h;
  assert (h + 1) * (h + 1) == h * h + 2 * h + 1;
}

ghost function isqrt(n: int): int
  requires n >= 0
{
  // the lemma shows isqrt_helper's last requires, which Dafny doesn't see for (n / 2 + 1) * (n / 2 + 1)
  if n == 0 then 0 else if n == 1 then 1 else if n <= 3 then 1 else half_above(n); isqrt_helper(n, 0, n / 2 + 1)
}

ghost function larger_count(n: int, x: int): int
{
  if (x * (x - 1)) / 2 + (n - x) > 2 * (n - (x + 1))
  then (x * (x - 1)) / 2 + (n - x)
  else 2 * (n - (x + 1))
}

ghost function compute_expected_result(n: int): int
  requires 1 <= n && n <= 2000000000
{
  larger_count(n, (isqrt(8 * n + 1) - 1) / 2)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 2000000000
  ensures valid_output(n, result)
  ensures result == compute_expected_result(n)
//== solution
lemma root_ge3(r: int, m: int)
  requires r >= 0
  requires (r + 1) * (r + 1) > m
  requires m >= 9
  ensures r >= 3
{
  if r <= 2 {
    assert (r + 1) * (r + 1) <= 3 * (r + 1);
    assert 3 * (r + 1) <= 9;
  }
}

lemma x_bound(r: int, x: int, n: int)
  requires x >= 1
  requires 2 * x + 1 <= r
  requires r * r <= 8 * n + 1
  ensures x * (x + 1) <= 2 * n
  ensures x * (x - 1) <= 2 * n
  ensures x <= n
{
  var s := 2 * x + 1;
  assert s * s <= r * s;
  assert r * s <= r * r;
  assert s * s == 4 * (x * (x + 1)) + 1;
  assert x * (x + 1) == x * (x - 1) + 2 * x;
  assert x * (x - 1) >= 0;
}

lemma lower(x: int)
  requires x >= 1
  ensures (x * (x - 1)) / 2 >= x - 1
{
  if x >= 2 {
    assert (x - 1) * (x - 2) >= 0;
  }
  assert x * (x - 1) == (x - 1) * (x - 2) + 2 * (x - 1);
}

lemma half_mono(a: int, b: int, c: int)
  requires a + 2 * b <= c
  ensures a / 2 + b <= c / 2
{
}

lemma mul_nonneg(a: int, b: int)
  requires a >= 0 && b >= 0
  ensures a * b >= 0
{
}

lemma upper_x(n: int, x: int)
  requires 1 <= x <= n
  ensures x * (x - 1) + 2 * (n - x) <= n * (n - 1)
{
  var d := n - x;
  assert n * (n - 1) == x * (x - 1) + d * (2 * x + d - 1);
  if d > 0 {
    mul_nonneg(d, 2 * x + d - 3);
    assert d * (2 * x + d - 1) == d * (2 * x + d - 3) + 2 * d;
  }
}

lemma upper_y(n: int, x: int)
  requires 1 <= x <= n
  ensures 4 * (n - (x + 1)) <= n * (n - 1)
{
  assert n * (n - 1) == (n - 2) * (n - 3) + 4 * n - 6;
  if n >= 3 {
    mul_nonneg(n - 2, n - 3);
  }
}

lemma upper(n: int, x: int)
  requires 1 <= x <= n
  ensures (x * (x - 1)) / 2 + (n - x) <= (n * (n - 1)) / 2
  ensures 2 * (n - (x + 1)) <= (n * (n - 1)) / 2
{
  upper_x(n, x);
  half_mono(x * (x - 1), n - x, n * (n - 1));
  upper_y(n, x);
  half_mono(0, 2 * (n - (x + 1)), n * (n - 1));
}

method solve(n: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 2000000000
  ensures valid_output(n, result)
  ensures result == compute_expected_result(n)
{
  var m: int := 8 * n + 1;
  half_above(m);
  var lo: int, hi: int := 0, m / 2 + 1;
  while hi - lo > 1
    invariant 0 <= lo < hi
    invariant lo * lo <= m && hi * hi > m
    invariant isqrt_helper(m, lo, hi) == isqrt(m)
    decreases hi - lo
  {
    var mid := (lo + hi) / 2;
    if mid * mid <= m {
      lo := mid;
    } else {
      hi := mid;
    }
  }
  assert isqrt(m) == lo;
  root_ge3(lo, m);
  var x := (lo - 1) / 2;
  x_bound(lo, x, n);
  lower(x);
  upper(n, x);
  var xed := (x * (x - 1)) / 2 + (n - x);
  var yed := 2 * (n - (x + 1));
  assert xed <= 2 * n;
  result := if xed > yed then xed else yed;
}
