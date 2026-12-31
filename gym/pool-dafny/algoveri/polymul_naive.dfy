//== preamble
ghost predicate coeffs_bounded(s: seq<int>)
{
  forall i: int :: 0 <= i < |s| ==> -1000000 <= s[i] && s[i] <= 1000000
}

ghost function spec_convolution_sum(a: seq<int>, b: seq<int>, k: int, current_i: int): int
  decreases if current_i < 0 then 0 else current_i + 1
{
  if current_i < 0
  then 0
  else (if current_i < |a| && k - current_i < |b| && k - current_i >= 0
        then a[current_i] * b[k - current_i]
        else 0)
       + spec_convolution_sum(a, b, k, current_i - 1)
}

ghost function spec_poly_mul_coeff(a: seq<int>, b: seq<int>, k: int): int
{
  spec_convolution_sum(a, b, k, k)
}
//== signature
method poly_multiply(a: vec<i64>, b: vec<i64>) returns (res: vec<i64>)
  requires |a| > 0
  requires |b| > 0
  requires |a| + |b| <= 1000
  requires coeffs_bounded(a)
  requires coeffs_bounded(b)
  ensures |res| == |a| + |b| - 1
  ensures forall k: int :: 0 <= k < |res| ==> res[k] == spec_poly_mul_coeff(a, b, k)
//== solution
lemma mul_le(x: int, y: int, c: int)
  requires x <= y
  requires c >= 0
  ensures c * x <= c * y
{
  assert c * y - c * x == c * (y - x);
}

lemma mul_bound(x: int, y: int)
  requires -1000000 <= x <= 1000000
  requires -1000000 <= y <= 1000000
  ensures -1000000000000 <= x * y <= 1000000000000
{
  var ax := if x >= 0 then x else -x;
  var ay := if y >= 0 then y else -y;
  mul_le(ay, 1000000, ax);
  mul_le(ax, 1000000, 1000000);
  mul_le(0, ay, ax);
  assert ax * 1000000 == 1000000 * ax;
  assert 0 <= ax * ay <= 1000000000000;
  if x >= 0 && y >= 0 {
    assert x * y == ax * ay;
  } else if x >= 0 {
    assert x * y == x * (-ay) == -(ax * ay);
  } else if y >= 0 {
    assert x * y == (-ax) * y == -(ax * ay);
  } else {
    assert x * y == (-ax) * (-ay) == ax * ay;
  }
}

method poly_multiply(a: vec<i64>, b: vec<i64>) returns (res: vec<i64>)
  requires |a| > 0
  requires |b| > 0
  requires |a| + |b| <= 1000
  requires coeffs_bounded(a)
  requires coeffs_bounded(b)
  ensures |res| == |a| + |b| - 1
  ensures forall k: int :: 0 <= k < |res| ==> res[k] == spec_poly_mul_coeff(a, b, k)
{
  var n := |a| + |b| - 1;
  res := [];
  var d := 0;
  while d < n
    invariant 0 <= d <= n
    invariant |res| == d
    invariant forall j: int :: 0 <= j < d ==> res[j] == spec_poly_mul_coeff(a, b, j)
  {
    var acc := 0;
    var i := 0;
    while i <= d
      invariant 0 <= i <= d + 1
      invariant -1000000000000 * i <= acc <= 1000000000000 * i
      invariant acc == spec_convolution_sum(a, b, d, i - 1)
    {
      if i < |a| && d - i < |b| {
        mul_bound(a[i], b[d - i]);
        acc := acc + a[i] * b[d - i];
      }
      i := i + 1;
    }
    assert acc == spec_poly_mul_coeff(a, b, d);
    res := res + [acc];
    d := d + 1;
  }
}
