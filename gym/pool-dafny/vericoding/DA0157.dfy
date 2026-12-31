//== preamble
ghost predicate valid_output(result: seq<int>, n: int, a: int, b: int)
{
  |result| == 3 && (result[0] >= 6 * n && ((result[1] > 0 && result[2] > 0) && (result[0] == result[1] * result[2] && ((result[1] >= a && result[2] >= b) || (result[1] >= b && result[2] >= a)))))
}
//== signature
method solve(n: i64, a: i64, b: i64) returns (result: vec<i64>)
  requires n > 0
  requires n <= 4000
  requires a > 0
  requires b > 0
  requires b <= 9223372036854775807 / a
  ensures valid_output(result, n, a, b)
  ensures forall x: int, y: int :: (((a <= x && x <= (result[0] - 1) / b) && (b <= y && y <= (result[0] - 1) / x)) && x * y < result[0]) ==> x * y < 6 * n
//== solution
// the port's other_side, a helper only the reference uses
ghost function other_side(m: int, b: int, u: int): int
  requires u >= 1
{
  if (m + (u - 1)) / u > b then (m + (u - 1)) / u else b
}

lemma mul_le(p: int, q: int, c: int)
  requires p <= q
  requires c >= 0
  ensures p * c <= q * c
{
  assert q * c - p * c == (q - p) * c;
}

lemma ab_fits(a: int, b: int)
  requires a > 0
  requires b > 0
  requires b <= 9223372036854775807 / a
  ensures a * b <= 9223372036854775807
{
  var big := 9223372036854775807;
  assert big == a * (big / a) + big % a;
  mul_le(b, big / a, a);
}

lemma ceil_le(m: int, x: int, y: int)
  requires m >= 1
  requires x >= 1
  requires x * y >= m
  ensures y >= (m + (x - 1)) / x
{
  var q := (m + (x - 1)) / x;
  assert m + (x - 1) == x * q + (m + (x - 1)) % x;
  if y < q {
    mul_le(y, q - 1, x);
    assert (q - 1) * x == q * x - x;
  }
}

lemma ceil_ge(m: int, x: int)
  requires m >= 1
  requires x >= 1
  ensures x * ((m + (x - 1)) / x) >= m
  ensures x * ((m + (x - 1)) / x) <= m + x - 1
{
  var q := (m + (x - 1)) / x;
  assert m + (x - 1) == x * q + (m + (x - 1)) % x;
}

lemma corner(a: int, b: int, x: int, y: int)
  requires a >= 1
  requires b >= 1
  requires a <= x
  requires b <= y
  ensures x * y >= a * b
{
  mul_le(a, x, b);
  mul_le(b, y, x);
}

// every room with sides u >= a and v >= b and area at least m has area at least bs
lemma point(m: int, a: int, b: int, xe: int, bs: int, u: int, v: int)
  requires m >= 1
  requires a >= 1
  requires b >= 1
  requires xe >= a
  requires bs <= xe * b
  requires forall w: int :: a <= w < xe ==> w * other_side(m, b, w) >= bs
  requires a <= u
  requires b <= v
  requires u * v >= m
  ensures u * v >= bs
{
  if u < xe {
    assert u * other_side(m, b, u) >= bs;
    ceil_le(m, u, v);
    mul_le(other_side(m, b, u), v, u);
  } else {
    corner(xe, b, u, v);
  }
}

// the second ensures, for a result whose area r[0] is at most that of each room point covers
lemma least(r: seq<int>, n: int, m: int, a: int, b: int, xe: int)
  requires |r| == 3
  requires n >= 1
  requires m == 6 * n
  requires a >= 1
  requires b >= 1
  requires xe >= a
  requires r[0] <= xe * b
  requires forall w: int :: a <= w < xe ==> w * other_side(m, b, w) >= r[0]
  ensures forall x: int, y: int :: (((a <= x && x <= (r[0] - 1) / b) && (b <= y && y <= (r[0] - 1) / x)) && x * y < r[0]) ==> x * y < 6 * n
{
  forall x: int, y: int | (((a <= x && x <= (r[0] - 1) / b) && (b <= y && y <= (r[0] - 1) / x)) && x * y < r[0])
    ensures x * y < 6 * n
  {
    if x * y >= m {
      point(m, a, b, xe, r[0], x, y);
    }
  }
}

// when a * b is already at least 6n, no room with sides x >= a and y >= b is smaller
lemma least_corner(r: seq<int>, n: int, a: int, b: int)
  requires |r| == 3
  requires a >= 1
  requires b >= 1
  requires r[0] == a * b
  ensures forall x: int, y: int :: (((a <= x && x <= (r[0] - 1) / b) && (b <= y && y <= (r[0] - 1) / x)) && x * y < r[0]) ==> x * y < 6 * n
{
  forall x: int, y: int | (((a <= x && x <= (r[0] - 1) / b) && (b <= y && y <= (r[0] - 1) / x)) && x * y < r[0])
    ensures x * y < 6 * n
  {
    corner(a, b, x, y);
  }
}

// xe, the least x whose room with side b has area at least m, lies above a, and its room fits
lemma start(m: int, a: int, b: int, xe: int)
  requires m >= 1
  requires a >= 1
  requires b >= 1
  requires a * b < m
  requires xe == (m + (b - 1)) / b
  ensures xe > a
  ensures m <= xe * b <= m + b - 1
  ensures b < m
{
  mul_le(1, a, b);
  ceil_ge(m, b);
  if xe <= a {
    mul_le(xe, a, b);
  }
}

// the least room with side x: x * other_side(m, b, x), at least m
lemma step(m: int, b: int, x: int)
  requires m >= 1
  requires b >= 1
  requires x >= 1
  ensures x * other_side(m, b, x) >= m
{
  var c := (m + (x - 1)) / x;
  ceil_ge(m, x);
  mul_le(c, other_side(m, b, x), x);
}

lemma sides(bs: int, sx: int, sy: int)
  requires sx >= 1
  requires sy >= 1
  requires bs == sx * sy
  ensures sx <= bs
  ensures sy <= bs
{
  mul_le(1, sy, sx);
  mul_le(1, sx, sy);
}

method solve(n: i64, a: i64, b: i64) returns (result: vec<i64>)
  requires n > 0
  requires n <= 4000
  requires a > 0
  requires b > 0
  requires b <= 9223372036854775807 / a
  ensures valid_output(result, n, a, b)
  ensures forall x: int, y: int :: (((a <= x && x <= (result[0] - 1) / b) && (b <= y && y <= (result[0] - 1) / x)) && x * y < result[0]) ==> x * y < 6 * n
{
  var m := 6 * n;
  ab_fits(a, b);
  var ab := a * b;
  if ab >= m {
    result := [ab, a, b];
    least_corner(result, n, a, b);
    return;
  }
  var xe := (m + (b - 1)) / b;
  start(m, a, b, xe);
  var bs := xe * b;
  var sx := xe;
  var sy := b;
  var x := a;
  while x < xe
    invariant a <= x <= xe
    invariant sx >= a && sy >= b && bs == sx * sy
    invariant m <= bs <= xe * b
    invariant forall w: int :: a <= w < x ==> w * other_side(m, b, w) >= bs
    decreases xe - x
  {
    var c := (m + (x - 1)) / x;
    var y := if c > b then c else b;
    assert y == other_side(m, b, x);
    step(m, b, x);
    var s := x * y;
    if s < bs {
      bs, sx, sy := s, x, y;
    }
    x := x + 1;
  }
  sides(bs, sx, sy);
  result := [bs, sx, sy];
  least(result, n, m, a, b, xe);
}
