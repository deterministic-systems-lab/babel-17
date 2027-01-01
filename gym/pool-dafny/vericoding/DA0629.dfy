//== preamble
ghost function power(base: int, exp: int): int
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}

ghost function expected_time(n: int, m: int): int
  requires ((1 <= n) && (n <= 100)) && (((1 <= m) && (m <= n)) && (m <= 5))
{
  (1900 * m + 100 * (n - m)) * power(2, m)
}
//== signature
method solve(n: i64, m: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires 1 <= m
  requires m <= n
  requires m <= 5
  ensures result == expected_time(n, m)
//== solution
method solve(n: i64, m: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires 1 <= m
  requires m <= n
  requires m <= 5
  ensures result == expected_time(n, m)
{
  var p := 1;
  var i := 0;
  while i < m
    invariant 0 <= i <= m
    invariant p == power(2, i)
    invariant 1 <= p <= 32
  {
    p := p * 2;
    i := i + 1;
  }
  var c := 1900 * m + 100 * (n - m);
  assert 0 < c <= 190000;
  assert c * p <= 190000 * 32;
  result := c * p;
}
