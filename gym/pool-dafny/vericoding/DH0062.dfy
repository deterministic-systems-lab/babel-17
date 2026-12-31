//== preamble
ghost predicate is_prime(n: int)
{
  n > 1 && (forall k: int :: (2 <= k && k < n) ==> n % k != 0)
}
//== signature
method largest_prime_factor(n: i64) returns (result: i64)
  requires n > 1
  requires n <= 100000
  requires !is_prime(n)
  ensures result > 1
  ensures n % result == 0
  ensures forall k: int :: ((k > result && k <= n) && n % k == 0) ==> !is_prime(k)
  ensures is_prime(result)
//== solution
method check_prime(m: i64) returns (res: bool)
  requires m >= 2
  ensures res == is_prime(m)
{
  var d := 2;
  while d < m
    invariant 2 <= d <= m
    invariant forall k: int :: 2 <= k < d ==> m % k != 0
  {
    if m % d == 0 {
      return false;
    }
    d := d + 1;
  }
  return true;
}

lemma mul_ge(p: int, d: int)
  requires p > 0
  requires d >= 1
  ensures p * d >= p
{
  assert p * d == p * (d - 1) + p;
  assert p * (d - 1) >= 0;
}

lemma mod_unique(x: int, p: int, q: int, m: int)
  requires p > 0
  requires 0 <= m < p
  requires x == p * q + m
  ensures x % p == m
{
  var d := q - x / p;
  assert x == p * (x / p) + x % p;
  assert 0 <= x % p < p;
  assert p * d == p * q - p * (x / p);
  assert p * d == x % p - m;
  if d >= 1 {
    mul_ge(p, d);
  }
  if d <= -1 {
    mul_ge(p, -d);
    assert p * (-d) == -(p * d);
  }
}

lemma div_trans(n: int, d: int, j: int)
  requires n > 0 && d > 0 && j > 0
  requires n % d == 0
  requires d % j == 0
  ensures n % j == 0
{
  var a, b := n / d, d / j;
  assert n == d * a + n % d;
  assert d == j * b + d % j;
  assert n == (j * b) * a;
  assert (j * b) * a == j * (b * a);
  mod_unique(n, j, b * a, 0);
}

lemma smallest_divisor_prime(n: int, d: int)
  requires 2 <= d <= n
  requires n % d == 0
  requires forall j: int :: 2 <= j < d ==> n % j != 0
  ensures is_prime(d)
{
  forall j: int | 2 <= j < d
    ensures d % j != 0
  {
    if d % j == 0 {
      div_trans(n, d, j);
    }
  }
}

lemma no_prime_free(n: int)
  requires n > 1
  requires forall k: int :: ((k > 1 && k <= n) && n % k == 0) ==> !is_prime(k)
  ensures false
{
  var d := 2;
  assert n % n == 0;
  while n % d != 0
    invariant 2 <= d <= n
    invariant forall j: int :: 2 <= j < d ==> n % j != 0
    decreases n - d
  {
    d := d + 1;
  }
  smallest_divisor_prime(n, d);
}

method largest_prime_factor(n: i64) returns (result: i64)
  requires n > 1
  requires n <= 100000
  requires !is_prime(n)
  ensures result > 1
  ensures n % result == 0
  ensures forall k: int :: ((k > result && k <= n) && n % k == 0) ==> !is_prime(k)
  ensures is_prime(result)
{
  var i := n - 1;
  while i > 1
    invariant 1 <= i < n
    invariant forall k: int :: ((k > i && k <= n) && n % k == 0) ==> !is_prime(k)
  {
    if n % i == 0 {
      var p := check_prime(i);
      if p {
        return i;
      }
    }
    i := i - 1;
  }
  no_prime_free(n);
  return 2;
}
