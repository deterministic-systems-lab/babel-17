//== preamble
ghost predicate valid_input(a: int, b: int)
{
  a > 1 && b >= 0
}

ghost function sockets_after_strips(strips: int, a: int): int
  requires a > 1 && strips >= 0
{
  1 + strips * (a - 1)
}

ghost predicate correct_result(a: int, b: int, result: int)
  requires valid_input(a, b)
{
  (result >= 0 && sockets_after_strips(result, a) >= b)
  && (result == 0 || sockets_after_strips(result - 1, a) < b)
}
//== signature
method solve(a: i64, b: i64) returns (result: i64)
  requires a > 1
  requires b >= 0
  ensures correct_result(a, b, result)
//== solution
lemma step(q: int, p: int)
  ensures (q + 1) * p == q * p + p
  ensures (q - 1) * p == q * p - p
{
}

lemma quotient_le(x: int, p: int)
  requires x >= 0 && p >= 1
  ensures x / p <= x
{
  var q := x / p;
  assert x == q * p + x % p;
  assert q >= 0;
  assert q * p == q + q * (p - 1);
  assert q * (p - 1) >= 0;
}

method solve(a: i64, b: i64) returns (result: i64)
  requires a > 1
  requires b >= 0
  ensures correct_result(a, b, result)
{
  if b <= 1 {
    return 0;
  }
  var p := a - 1;
  var q := (b - 1) / p;
  var r := (b - 1) % p;
  assert b - 1 == q * p + r && 0 <= r < p;
  quotient_le(b - 1, p);
  step(q, p);
  if r == 0 {
    assert q >= 1;
    assert sockets_after_strips(q, a) == 1 + q * p;
    assert sockets_after_strips(q - 1, a) == 1 + q * p - p;
    result := q;
  } else {
    assert sockets_after_strips(q + 1, a) == 1 + q * p + p;
    assert sockets_after_strips(q, a) == 1 + q * p;
    result := q + 1;
  }
}
