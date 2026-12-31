//== preamble
ghost function abs(x: int): int
{
  if x < 0 then -x else x
}

ghost function gcd(x: int, y: int): int
  requires x >= 0 && y >= 0
  decreases y
{
  if y == 0 then x else gcd(y, x % y)
}
//== signature
method lcm_int(a: i64, b: i64) returns (result: i64)
  requires a != 0
  requires b != 0
  requires a > -9223372036854775808
  requires b > -9223372036854775808
  requires in_i64(abs(a) * abs(b))
  ensures result >= 0
  ensures tmod(result, a) == 0
  ensures tmod(result, b) == 0
  ensures result > 0
  ensures result * gcd(abs(a), abs(b)) == abs(a) * abs(b)
//== solution
lemma mul_pos(d: int, t: int)
  requires d > 0 && t >= 1
  ensures d * t >= d
{
  assert d * t == d + d * (t - 1);
}

lemma mul_mod(d: int, k: int)
  requires d != 0
  ensures (d * k) % d == 0
{
  var q, m := (d * k) / d, (d * k) % d;
  assert d * k == d * q + m;
  assert 0 <= m < abs(d);
  assert d * (k - q) == m;
  if k - q >= 1 {
    if d > 0 {
      mul_pos(d, k - q);
    } else {
      mul_pos(-d, k - q);
      assert (-d) * (k - q) == -m;
    }
  } else if k - q <= -1 {
    if d > 0 {
      mul_pos(d, q - k);
      assert d * (q - k) == -m;
    } else {
      mul_pos(-d, q - k);
      assert (-d) * (q - k) == m;
    }
  }
}

lemma gcd_div(x: int, y: int)
  requires x >= 0 && y >= 0 && x + y > 0
  ensures gcd(x, y) > 0
  ensures x % gcd(x, y) == 0
  ensures y % gcd(x, y) == 0
  decreases y
{
  if y == 0 {
    mul_mod(x, 1);
    mul_mod(x, 0);
  } else {
    gcd_div(y, x % y);
    var g := gcd(y, x % y);
    assert gcd(x, y) == g;
    var p, r := y / g, (x % y) / g;
    assert y == g * p;
    assert x % y == g * r;
    assert x == y * (x / y) + x % y;
    assert x == g * (p * (x / y) + r);
    mul_mod(g, p * (x / y) + r);
  }
}

lemma lcm_arith(x: int, y: int, u: int)
  requires x >= 1 && y >= 1 && u >= 1
  requires x % u == 0 && y % u == 0
  ensures 0 < (x / u) * y <= x * y
  ensures ((x / u) * y) * u == x * y
  ensures (x / u) * y == x * (y / u)
{
  var kx, ky := x / u, y / u;
  assert x == u * kx + x % u;
  assert y == u * ky + y % u;
  assert x == u * kx;
  assert y == u * ky;
  var r := kx * y;
  assert r == kx * (u * ky);
  assert r == x * ky;
  assert r * u == x * y;
  if kx < 1 {
    if kx < 0 {
      mul_pos(u, -kx);
    }
    assert false;
  }
  if ky < 1 {
    if ky < 0 {
      mul_pos(u, -ky);
    }
    assert false;
  }
  mul_pos(x, ky);
  mul_pos(r, u);
}

lemma tmod_abs(a: int, k: int)
  requires a != 0 && k >= 0
  ensures tmod(abs(a) * k, a) == 0
{
  var r := abs(a) * k;
  if a < 0 {
    assert r == a * (-k);
    mul_mod(a, -k);
  } else {
    assert r == a * k;
    mul_mod(a, k);
  }
  assert r >= 0;
  assert tdiv(r, a) == r / a;
  assert r == a * (r / a) + r % a;
}

method lcm_int(a: i64, b: i64) returns (result: i64)
  requires a != 0
  requires b != 0
  requires a > -9223372036854775808
  requires b > -9223372036854775808
  requires in_i64(abs(a) * abs(b))
  ensures result >= 0
  ensures tmod(result, a) == 0
  ensures tmod(result, b) == 0
  ensures result > 0
  ensures result * gcd(abs(a), abs(b)) == abs(a) * abs(b)
{
  var x: int := if a < 0 then -a else a;
  var y: int := if b < 0 then -b else b;
  var u, v := x, y;
  while v != 0
    invariant u > 0 && v >= 0
    invariant gcd(u, v) == gcd(x, y)
    decreases v
  {
    u, v := v, u % v;
  }
  gcd_div(x, y);
  assert u == gcd(x, y);
  lcm_arith(x, y, u);
  var r := (x / u) * y;
  assert x == abs(a) && y == abs(b);
  tmod_abs(a, y / u);
  tmod_abs(b, x / u);
  assert r == abs(b) * (x / u);
  result := r;
}
