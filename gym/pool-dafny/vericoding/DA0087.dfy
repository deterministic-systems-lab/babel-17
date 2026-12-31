//== preamble
ghost function digit_sum(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 0 else n % 10 + digit_sum(n / 10)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 100000
  ensures n == 1 ==> result == -1
  ensures n > 1 && result > 0 ==> result * result + digit_sum(result) * result == n
  ensures n > 1 && result > 0 ==> (forall y: int :: y > 0 && y < result ==> y * y + digit_sum(y) * y != n)
  ensures n > 1 && result == -1 ==> (forall x: int :: x > 0 && x <= n ==> x * x + digit_sum(x) * x != n)
  ensures result == -1 || result > 0
//== solution
method digits(m: int) returns (s: int)
  requires m >= 0
  ensures s == digit_sum(m)
  ensures 0 <= s <= m
{
  s := 0;
  var r := m;
  while r > 0
    invariant r >= 0 && s >= 0
    invariant s + r <= m
    invariant s + digit_sum(r) == digit_sum(m)
    decreases r
  {
    s := s + r % 10;
    r := r / 10;
  }
}

lemma digit_sum_nonneg(m: int)
  requires m >= 0
  ensures digit_sum(m) >= 0
  decreases m
{
  if m > 0 {
    digit_sum_nonneg(m / 10);
  }
}

lemma mul_le(a: int, b: int, c: int)
  requires a <= b
  requires c >= 0
  ensures c * a <= c * b
{
  assert c * b - c * a == c * (b - a);
}

lemma no_root_above(y: int, x: int, n: int)
  requires x >= 1
  requires y >= x
  requires x * x > n
  ensures y * y + digit_sum(y) * y != n
{
  digit_sum_nonneg(y);
  mul_le(x, y, y);
  mul_le(x, y, x);
  mul_le(0, digit_sum(y), y);
  assert y * y >= x * x;
  assert digit_sum(y) * y >= 0;
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 100000
  ensures n == 1 ==> result == -1
  ensures n > 1 && result > 0 ==> result * result + digit_sum(result) * result == n
  ensures n > 1 && result > 0 ==> (forall y: int :: y > 0 && y < result ==> y * y + digit_sum(y) * y != n)
  ensures n > 1 && result == -1 ==> (forall x: int :: x > 0 && x <= n ==> x * x + digit_sum(x) * x != n)
  ensures result == -1 || result > 0
{
  if n == 1 {
    return -1;
  }
  var x := 1;
  while x <= n
    invariant 1 <= x <= n + 1
    invariant forall y: int :: y > 0 && y < x ==> y * y + digit_sum(y) * y != n
    decreases n - x
  {
    if x * x > n {
      forall y: int | y >= x
        ensures y * y + digit_sum(y) * y != n
      {
        no_root_above(y, x, n);
      }
      return -1;
    }
    var ds := digits(x);
    if x * x + ds * x == n {
      return x;
    }
    x := x + 1;
  }
  return -1;
}
