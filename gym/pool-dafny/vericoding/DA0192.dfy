//== preamble
ghost predicate valid_input(n: int, k: int)
{
  n >= 1 && k >= 2
}

ghost predicate satisfies_constraint(x: int, n: int, k: int)
{
  (x > 0 && k > 0) && (x / k) * (x % k) == n
}
//== signature
method solve(n: i64, k: i64) returns (result: i64)
  requires valid_input(n, k)
  requires n <= 850
  requires k <= 850
  ensures result > 0
  ensures satisfies_constraint(result, n, k)
  ensures forall x: int :: ((x > 0 && x < result) && (x / k) * (x % k) == n) ==> result <= x
//== solution
lemma mul_le(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures c * a <= c * b
{
  assert c * b - c * a == c * (b - a);
}

lemma divmod_unique(x: int, d: int, q: int, r: int)
  requires d > 0 && 0 <= r < d && x == d * q + r
  ensures x / d == q && x % d == r
{
  var q2, r2 := x / d, x % d;
  assert x == d * q2 + r2 && 0 <= r2 < d;
  if q > q2 {
    mul_le(q2 + 1, q, d);
    assert d * (q2 + 1) == d * q2 + d;
  } else if q < q2 {
    mul_le(q + 1, q2, d);
    assert d * (q + 1) == d * q + d;
  }
}

lemma no_smaller(n: int, k: int, r: int, x: int)
  requires n >= 1 && k >= 2 && 1 <= r < k && n % r == 0
  requires forall t: int :: r < t < k ==> n % t != 0
  requires x > 0 && (x / k) * (x % k) == n
  ensures (n / r) * k + r <= x
{
  var q, m, a := x / k, x % k, n / r;
  assert x == k * q + m && 0 <= m < k;
  assert n == r * a;
  if q < 0 {
    mul_le(q, -1, k);
    assert false;
  }
  if m == 0 {
    assert q * m == 0;
  }
  if q == 0 {
    assert q * m == 0;
  }
  assert m >= 1 && q >= 1;
  divmod_unique(n, m, q, 0);
  assert n % m == 0;
  assert m <= r;
  if a <= 0 {
    mul_le(a, 0, r);
    assert false;
  }
  if m == r {
    divmod_unique(n, r, q, 0);
    assert q == a;
    assert x == q * k + r;
  } else {
    if q <= a {
      mul_le(q, a, m);
      mul_le(m, r - 1, a);
      assert a * (r - 1) == a * r - a;
      assert false;
    }
    mul_le(a + 1, q, k);
    assert k * (a + 1) == k * a + k;
  }
}

lemma bound(n: int, k: int, r: int)
  requires 1 <= n <= 850 && 2 <= k <= 850 && 1 <= r
  ensures 0 <= n / r && (n / r) * k <= 850 * 850
{
  var a := n / r;
  assert n == r * a + n % r && 0 <= n % r;
  if a < 0 {
    mul_le(a, -1, r);
    assert false;
  }
  mul_le(1, r, a);
  assert a <= n;
  mul_le(a, 850, k);
  mul_le(k, 850, 850);
}

method solve(n: i64, k: i64) returns (result: i64)
  requires valid_input(n, k)
  requires n <= 850
  requires k <= 850
  ensures result > 0
  ensures satisfies_constraint(result, n, k)
  ensures forall x: int :: ((x > 0 && x < result) && (x / k) * (x % k) == n) ==> result <= x
{
  var r := k - 1;
  while n % r != 0
    invariant 1 <= r < k
    invariant forall t: int :: r < t < k ==> n % t != 0
    decreases r
  {
    assert r != 1 by {
      if r == 1 {
        divmod_unique(n, 1, n, 0);
      }
    }
    r := r - 1;
  }
  forall x: int | x > 0 && (x / k) * (x % k) == n
    ensures (n / r) * k + r <= x
  {
    no_smaller(n, k, r, x);
  }
  bound(n, k, r);
  var a := n / r;
  assert n == r * a;
  result := a * k + r;
  divmod_unique(result, k, a, r);
  assert (result / k) * (result % k) == a * r;
  assert a >= 1 by {
    if a <= 0 {
      mul_le(a, 0, r);
    }
  }
  mul_le(0, a, k);
}
