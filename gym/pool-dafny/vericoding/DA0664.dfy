//== preamble
ghost predicate valid_input(n: int)
{
  1 <= n && n <= 100
}

ghost function total_cost(n: int): int
  requires valid_input(n)
{
  800 * n
}

ghost function cashback(n: int): int
  requires valid_input(n)
{
  (n / 15) * 200
}

ghost function net_amount(n: int): int
  requires valid_input(n)
{
  total_cost(n) - cashback(n)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  ensures result == net_amount(n)
//== solution
method solve(n: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  ensures result == net_amount(n)
{
  var total := 800 * n;
  var back := (n / 15) * 200;
  result := total - back;
}
