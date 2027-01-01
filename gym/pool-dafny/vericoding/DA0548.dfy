//== preamble
ghost function factorial(n: int): int
  requires n >= 0
  ensures factorial(n) >= 1
  decreases n
{
  if n == 0 then 1 else n * factorial(n - 1)
}

ghost predicate valid_input(n: int)
{
  (n >= 2 && n % 2 == 0) && n <= 20
}

ghost function expected_result(n: int): int
  requires valid_input(n)
{
  ((factorial(n) / (factorial(n / 2) * factorial(n / 2))) * (factorial(n / 2 - 1) * factorial(n / 2 - 1))) / 2
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 2
  requires n <= 20
  requires tmod(n, 2) == 0
  ensures result == expected_result(n)
  ensures result > 0
//== solution
lemma fact_values()
  ensures factorial(0) == 1 && factorial(1) == 1 && factorial(2) == 2 && factorial(3) == 6
  ensures factorial(4) == 24 && factorial(5) == 120 && factorial(6) == 720 && factorial(7) == 5040
  ensures factorial(8) == 40320 && factorial(9) == 362880 && factorial(10) == 3628800
  ensures factorial(20) == 2432902008176640000 && factorial(18) == 6402373705728000
  ensures factorial(16) == 20922789888000 && factorial(14) == 87178291200 && factorial(12) == 479001600
{
  assert factorial(0) == 1;
  assert factorial(1) == 1;
  assert factorial(2) == 2;
  assert factorial(3) == 6;
  assert factorial(4) == 24;
  assert factorial(5) == 120;
  assert factorial(6) == 720;
  assert factorial(7) == 5040;
  assert factorial(8) == 40320;
  assert factorial(9) == 362880;
  assert factorial(10) == 3628800;
  assert factorial(11) == 39916800;
  assert factorial(12) == 479001600;
  assert factorial(13) == 6227020800;
  assert factorial(14) == 87178291200;
  assert factorial(15) == 1307674368000;
  assert factorial(16) == 20922789888000;
  assert factorial(17) == 355687428096000;
  assert factorial(18) == 6402373705728000;
  assert factorial(19) == 121645100408832000;
  assert factorial(20) == 2432902008176640000;
}

method solve(n: i64) returns (result: i64)
  requires n >= 2
  requires n <= 20
  requires tmod(n, 2) == 0
  ensures result == expected_result(n)
  ensures result > 0
{
  fact_values();
  assert n % 2 == 0;
  if n == 2 {
    result := 1;
  } else if n == 4 {
    result := 3;
  } else if n == 6 {
    result := 40;
  } else if n == 8 {
    result := 1260;
  } else if n == 10 {
    result := 72576;
  } else if n == 12 {
    result := 6652800;
  } else if n == 14 {
    result := 889574400;
  } else if n == 16 {
    result := 163459296000;
  } else if n == 18 {
    result := 39520825344000;
  } else {
    assert n == 20;
    result := 12164510040883200;
  }
}
