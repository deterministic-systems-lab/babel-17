//== preamble
ghost function sum_of_digits(x: int): int
  requires x >= 0
  decreases x
{
  if x == 0 then 0 else x % 10 + sum_of_digits(x / 10)
}

ghost predicate is_sum_divisible_by(x: int, d: int)
  requires x >= 0
  requires d > 0
{
  sum_of_digits(x) % d == 0
}

ghost function count_upto(m: int, d: int): int
  requires m >= 0
  requires d > 0
  decreases m
{
  if m == 0 then 0 else count_upto(m - 1, d) + (if is_sum_divisible_by(m - 1, d) then 1 else 0)
}
//== signature
method count_sum_divisible_by(n: i64, d: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  requires d > 0
  ensures result >= 0
  ensures result <= n
  ensures result == count_upto(n, d)
//== solution
method digit_sum(x: i64) returns (s: i64)
  requires x >= 0
  ensures s == sum_of_digits(x)
{
  var acc: int := 0;
  var r: int := x;
  while r > 0
    invariant r >= 0 && acc >= 0
    invariant acc + r <= x
    invariant acc + sum_of_digits(r) == sum_of_digits(x)
    decreases r
  {
    acc := acc + r % 10;
    r := r / 10;
  }
  s := acc;
}

method count_sum_divisible_by(n: i64, d: i64) returns (result: i64)
  requires n >= 0
  requires n <= 998
  requires d > 0
  ensures result >= 0
  ensures result <= n
  ensures result == count_upto(n, d)
{
  var res: int := 0;
  var i: int := 0;
  while i < n
    invariant 0 <= i <= n
    invariant 0 <= res <= i
    invariant res == count_upto(i, d)
  {
    var s := digit_sum(i);
    if s % d == 0 {
      res := res + 1;
    }
    i := i + 1;
  }
  result := res;
}
