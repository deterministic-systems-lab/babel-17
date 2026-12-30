//== preamble
ghost predicate valid_input(n: int, a: int, b: int)
{
  (n >= 1 && (1 <= a && a <= n)) && (-100 <= b && b <= 100)
}

ghost function final_entrance(n: int, a: int, b: int): int
  requires valid_input(n, a, b)
{
  (tmod(a - 1 + b, n) + n) % n + 1
}

ghost predicate valid_output(result: int, n: int)
{
  1 <= result && result <= n
}
//== signature
method solve(n: i64, a: i64, b: i64) returns (result: i64)
  requires n >= 1
  requires 1 <= a
  requires a <= n
  requires -100 <= b
  requires b <= 100
  requires in_i64(a - 1 + b)
  ensures valid_output(result, n)
  ensures result == final_entrance(n, a, b)
//== solution
lemma tmod_range(x: int, n: int)
  requires n >= 1
  ensures x >= 0 ==> tmod(x, n) == x % n
  ensures x < 0 ==> -n < tmod(x, n) <= 0
{
  if x >= 0 {
    assert tdiv(x, n) == x / n;
    assert x == (x / n) * n + x % n;
  } else {
    var q := (-x) / n;
    assert tdiv(x, n) == -q;
    assert -x == q * n + (-x) % n;
    assert tmod(x, n) == x + n * q;
  }
}

lemma mod_small(y: int, n: int)
  requires 0 <= y < 2 * n
  ensures y < n ==> y % n == y
  ensures y >= n ==> y % n == y - n
{
  var q, r := y / n, y % n;
  assert y == q * n + r && 0 <= r < n;
  if q < 0 {
    assert q * n <= -n;
  } else if q >= 2 {
    assert q * n >= 2 * n;
  }
  assert q == 0 || q == 1;
}

method solve(n: i64, a: i64, b: i64) returns (result: i64)
  requires n >= 1
  requires 1 <= a
  requires a <= n
  requires -100 <= b
  requires b <= 100
  requires in_i64(a - 1 + b)
  ensures valid_output(result, n)
  ensures result == final_entrance(n, a, b)
{
  var r := tmod(a - 1 + b, n);
  tmod_range(a - 1 + b, n);
  mod_small(r + n, n);
  if r < 0 {
    result := r + n + 1;
  } else {
    result := r + 1;
  }
}
