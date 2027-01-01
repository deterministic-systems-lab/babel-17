//== preamble
ghost function num_digits(n: int): int
  requires n >= 1
  decreases n
{
  if n < 10 then 1 else 1 + num_digits(n / 10)
}

ghost function f(a: int, b: int): int
  requires a >= 1 && b >= 1
{
  if num_digits(a) > num_digits(b) then num_digits(a) else num_digits(b)
}

ghost predicate is_factor_pair(a: int, b: int, n: int)
{
  (a >= 1 && b >= 1) && a * b == n
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 100000
  ensures result >= 1
  ensures exists a: int, b: int :: (((1 <= a && a <= n) && b == n / a) && is_factor_pair(a, b, n)) && result == f(a, b)
  ensures forall a: int, b: int :: (((1 <= a && a <= n) && b == n / a) && is_factor_pair(a, b, n)) ==> result <= f(a, b)
//== solution
function digits(m: int): int
  requires m >= 1
  ensures digits(m) == num_digits(m)
  ensures 1 <= digits(m) <= m
  decreases m
{
  if m < 10 then 1 else 1 + digits(m / 10)
}

opaque ghost predicate covered(n: int, a: int, best: int)
{
  forall c: int, d: int :: (((1 <= c && c < a) && d == n / c) && is_factor_pair(c, d, n)) ==> best <= f(c, d)
}

lemma mul_le(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures c * a <= c * b
{
  assert c * (b - a) >= 0;
}

lemma mul_div(g: int, x: int)
  requires g >= 1
  ensures (g * x) / g == x
{
  var q, r := (g * x) / g, (g * x) % g;
  assert g * x == g * q + r && 0 <= r < g;
  assert g * (x - q) == r;
  if x - q >= 1 {
    mul_le(1, x - q, g);
  } else if x - q <= -1 {
    mul_le(x - q, -1, g);
  }
}

lemma factor_iff(n: int, a: int)
  requires n >= 1 && a >= 1
  ensures is_factor_pair(a, n / a, n) <==> n % a == 0
{
  var q, r := n / a, n % a;
  assert n == a * q + r && 0 <= r < a;
  if r == 0 && q <= 0 {
    mul_le(q, 0, a);
  }
}

lemma cover_start(n: int, best: int)
  requires n >= 1 && best == f(1, n)
  ensures covered(n, 2, best)
{
  reveal covered();
  assert n / 1 == n;
}

lemma cover_step(n: int, a: int, b0: int, b1: int)
  requires n >= 1 && a >= 1 && covered(n, a, b0) && b1 <= b0
  requires is_factor_pair(a, n / a, n) ==> b1 <= f(a, n / a)
  ensures covered(n, a + 1, b1)
{
  reveal covered();
}

lemma final_cover(n: int, a: int, best: int, x: int, y: int)
  requires n >= 1 && a >= 1 && a * a > n && covered(n, a, best)
  ensures (((1 <= x && x <= n) && y == n / x) && is_factor_pair(x, y, n)) ==> best <= f(x, y)
{
  reveal covered();
  if (((1 <= x && x <= n) && y == n / x) && is_factor_pair(x, y, n)) && x >= a {
    if y >= a {
      mul_le(a, y, a);
      mul_le(a, x, y);
      assert a * a <= x * y;
      assert false;
    }
    mul_div(y, x);
    assert y * x == n;
    assert n / y == x;
    assert is_factor_pair(y, x, n);
    assert best <= f(y, x);
  }
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 100000
  ensures result >= 1
  ensures exists a: int, b: int :: (((1 <= a && a <= n) && b == n / a) && is_factor_pair(a, b, n)) && result == f(a, b)
  ensures forall a: int, b: int :: (((1 <= a && a <= n) && b == n / a) && is_factor_pair(a, b, n)) ==> result <= f(a, b)
{
  var best := digits(n);
  ghost var wa := 1;
  assert n / 1 == n;
  assert is_factor_pair(1, n, n);
  assert num_digits(1) == 1;
  assert best == f(1, n);
  cover_start(n, best);
  var a := 2;
  while a * a <= n
    invariant 2 <= a <= n + 1
    invariant 1 <= best <= n
    invariant 1 <= wa <= n
    invariant is_factor_pair(wa, n / wa, n)
    invariant best == f(wa, n / wa)
    invariant covered(n, a, best)
    decreases n - a
  {
    mul_le(1, a, a);
    factor_iff(n, a);
    var b0 := best;
    if n % a == 0 {
      var q := n / a;
      var da := digits(a);
      var db := digits(q);
      var fab := if da > db then da else db;
      if fab < best {
        best := fab;
        wa := a;
      }
    }
    cover_step(n, a, b0, best);
    a := a + 1;
  }
  forall x: int, y: int
    ensures (((1 <= x && x <= n) && y == n / x) && is_factor_pair(x, y, n)) ==> best <= f(x, y)
  {
    final_cover(n, a, best, x, y);
  }
  assert ((1 <= wa && wa <= n) && n / wa == n / wa) && is_factor_pair(wa, n / wa, n) && best == f(wa, n / wa);
  result := best;
}
