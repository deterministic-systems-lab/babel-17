//== preamble
ghost predicate valid_input(n: int, m: int, k: int)
{
  (n >= 1 && m >= 1) && (k >= 0 && k <= n - 1)
}

ghost function factorial(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 1 else n * factorial(n - 1)
}

ghost function binomial(n: int, k: int): int
  requires n >= 0
  requires k >= 0
  requires k <= n
{
  if factorial(k) == 0 || factorial(n - k) == 0 then 0
  else factorial(n) / (factorial(k) * factorial(n - k))
}

ghost function power(base: int, exp: int): int
  requires base >= 0
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else base * power(base, exp - 1)
}

ghost function expected_result(n: int, m: int, k: int): int
  requires valid_input(n, m, k)
{
  (m * power(m - 1, k) * binomial(n - 1, k)) % 998244353
}
//== signature
method solve(n: i64, m: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 800
  requires m >= 1
  requires k >= 0
  requires k <= n - 1
  ensures result >= 0
  ensures result < 998244353
  ensures result == expected_result(n, m, k)
//== solution
// Dafny computes with unbounded integers, so the reference computes the spec's own expression exactly:
// (m - 1)^k has at most 63 * 799 bits, (n - 1)! at most 6,600.
method fact(x: int) returns (f: int)
  requires x >= 0
  ensures f == factorial(x)
{
  f := 1;
  var i := 0;
  while i < x
    invariant 0 <= i <= x
    invariant f == factorial(i)
    decreases x - i
  {
    i := i + 1;
    f := i * f;
  }
}

method solve(n: i64, m: i64, k: i64) returns (result: i64)
  requires n >= 1
  requires n <= 800
  requires m >= 1
  requires k >= 0
  requires k <= n - 1
  ensures result >= 0
  ensures result < 998244353
  ensures result == expected_result(n, m, k)
{
  var p := 1;
  var i := 0;
  while i < k
    invariant 0 <= i <= k
    invariant p == power(m - 1, i)
    decreases k - i
  {
    p := (m - 1) * p;
    i := i + 1;
  }
  var fn1 := fact(n - 1);
  var fk := fact(k);
  var fnk := fact(n - 1 - k);
  var c := if fk == 0 || fnk == 0 then 0 else fn1 / (fk * fnk);
  assert c == binomial(n - 1, k);
  result := (m * p * c) % 998244353;
}
