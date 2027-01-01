//== preamble
lemma div_decreases(n: int, p: int)
  requires n > 0 && p > 1
  ensures 0 <= n / p < n
{
  var q := n / p;
  assert n == p * q + n % p && 0 <= n % p < p;
  assert q >= 0;
  assert p * q == q + (p - 1) * q;
  assert (p - 1) * q >= q;
}

ghost function factors_in_factorial(n: int, p: int): int
  requires p > 1
  requires n >= 0
  decreases n
{
  // the lemma shows the port's decreases holds, which Dafny doesn't see for n / p
  if n == 0 then 0 else div_decreases(n, p); n / p + factors_in_factorial(n / p, p)
}

ghost function factors_in_double_factorial(n: int, p: int): int
  requires p > 1
  requires n >= 0
  decreases n
{
  if n <= 0
  then 0
  else if n % 2 == 1
  then factors_in_factorial(n, p) - factors_in_double_factorial(n - 1, p)
  else factors_in_factorial(n / 2, p) + (if p == 2 then n / 2 else 0)
}

ghost predicate valid_result(n: int, result: int)
  requires n >= 0
{
  result >= 0
  && result == (if factors_in_double_factorial(n, 2) < factors_in_double_factorial(n, 5)
                then factors_in_double_factorial(n, 2)
                else factors_in_double_factorial(n, 5))
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 0
  ensures valid_result(n, result)
//== solution
lemma div_mono(a: int, b: int, p: int)
  requires p > 1 && 0 <= a <= b
  ensures 0 <= a / p <= b / p
{
  var qa, qb := a / p, b / p;
  assert a == p * qa + a % p && 0 <= a % p < p;
  assert b == p * qb + b % p && 0 <= b % p < p;
  if qa < 0 {
    assert p * qa <= qa;
  }
  if qa > qb {
    assert p * qa >= p * (qb + 1);
    assert p * (qb + 1) == p * qb + p;
  }
}

lemma div_le(a: int, p: int)
  requires p > 1 && 0 <= a
  ensures a / p <= a
{
  if a > 0 {
    div_decreases(a, p);
  }
}

lemma ff_mono(a: int, b: int, p: int)
  requires p > 1 && 0 <= a <= b
  ensures factors_in_factorial(a, p) <= factors_in_factorial(b, p)
  decreases b
{
  if b > 0 {
    var qa, qb := a / p, b / p;
    div_mono(a, b, p);
    div_decreases(b, p);
    ff_mono(qa, qb, p);
    assert factors_in_factorial(b, p) == qb + factors_in_factorial(qb, p);
    if a > 0 {
      assert factors_in_factorial(a, p) == qa + factors_in_factorial(qa, p);
    }
  }
}

lemma odd_gen(n: int, p: int)
  requires p > 1 && n >= 1 && n % 2 == 1
  ensures factors_in_double_factorial(n, p)
          == factors_in_factorial(n, p) - (factors_in_factorial(n / 2, p) + (if p == 2 then n / 2 else 0))
{
  assert (n - 1) % 2 == 0;
  assert (n - 1) / 2 == n / 2;
}

lemma mul_le(a: int, b: int, c: int)
  requires 0 <= a <= b && 0 <= c
  ensures 0 <= a * c <= b * c
{
}

lemma div_half(n: int, p: int)
  requires n >= 0 && p > 1
  ensures 0 <= 2 * (n / p) <= n
{
  var q := n / p;
  assert n == p * q + n % p && 0 <= n % p < p;
  div_mono(0, n, p);
  mul_le(2, p, q);
}

method ff(n: int, p: int) returns (r: int)
  requires n >= 0 && p > 1
  ensures r == factors_in_factorial(n, p)
  ensures 0 <= r <= n
{
  var q := n;
  var s := 0;
  while q > 0
    invariant q >= 0 && s >= 0
    invariant s + q <= n
    invariant s + factors_in_factorial(q, p) == factors_in_factorial(n, p)
    decreases q
  {
    var q2 := q / p;
    div_half(q, p);
    assert factors_in_factorial(q, p) == q2 + factors_in_factorial(q2, p);
    q := q2;
    s := s + q2;
  }
  r := s;
}

method solve(n: i64) returns (result: i64)
  requires n >= 0
  ensures valid_result(n, result)
{
  if n % 2 == 1 {
    odd_gen(n, 2);
    odd_gen(n, 5);
    ff_mono(n / 2, n, 5);
    return 0;
  }
  var h := n / 2;
  var f2 := ff(h, 2);
  var f5 := ff(h, 5);
  var t2 := f2 + h;
  if t2 < f5 {
    result := t2;
  } else {
    result := f5;
  }
}
