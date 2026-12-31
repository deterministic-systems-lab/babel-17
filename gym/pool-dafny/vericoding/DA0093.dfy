//== preamble
ghost predicate valid_input(n: int)
{
  n >= 10 || n <= -10
}

ghost function delete_last_digit(m: int): int
  requires m >= 0
{
  m / 10
}

ghost function delete_digit_before_last(m: int): int
  requires m >= 0
{
  (m / 100) * 10 + m % 10
}

ghost function max_balance_after_operation(n: int): int
  requires valid_input(n)
{
  if n >= 0 then n
  else if -delete_last_digit(-n) > -delete_digit_before_last(-n) then -delete_last_digit(-n)
  else -delete_digit_before_last(-n)
}
//== signature
method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  ensures result == max_balance_after_operation(n)
//== solution
method solve(n: i64) returns (result: i64)
  requires valid_input(n)
  ensures result == max_balance_after_operation(n)
{
  if n >= 0 {
    return n;
  }
  var m := -n;
  var a := -(m / 10);
  var b := -((m / 100) * 10 + m % 10);
  assert a == -delete_last_digit(-n) && b == -delete_digit_before_last(-n);
  result := if a > b then a else b;
}
