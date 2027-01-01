//== preamble
ghost function power(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}
//== signature
method modp(n: i64, p: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  requires p > 0
  requires in_i64((p - 1) * (p - 1))
  ensures result >= 0
  ensures result < p
  ensures result == power(2, n) % p
//== solution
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

lemma double(p: int, q: int, r: int)
  ensures 2 * (p * q + r) == p * (2 * q) + 2 * r
  ensures p * (2 * q) + 2 * r == p * (2 * q + 1) + (2 * r - p)
{
}

method modp(n: i64, p: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  requires p > 0
  requires in_i64((p - 1) * (p - 1))
  ensures result >= 0
  ensures result < p
  ensures result == power(2, n) % p
{
  var r: int := 1;
  ghost var q: int := 0;
  if r >= p {
    r := 0;
    q := 1;
  }
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant 0 <= r < p
    invariant power(2, i) == p * q + r
  {
    assert power(2, i + 1) == 2 * power(2, i);
    double(p, q, r);
    r := 2 * r;
    q := 2 * q;
    if r >= p {
      r := r - p;
      q := q + 1;
    }
    i := i + 1;
  }
  mod_unique(power(2, n), p, q, r);
  result := r;
}
