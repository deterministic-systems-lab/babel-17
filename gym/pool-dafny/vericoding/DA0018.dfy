//== preamble
ghost function days_in_month(m: int): int
  requires 1 <= m <= 12
{
  [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1]
}

ghost function columns_needed(m: int, d: int): int
  requires (1 <= m <= 12) && (1 <= d <= 7)
{
  1 + ((d - 1) + days_in_month(m) - 1) / 7
}
//== signature
method solve(m: i64, d: i64) returns (result: i64)
  requires 1 <= m
  requires m <= 12
  requires 1 <= d
  requires d <= 7
  ensures result == columns_needed(m, d)
  ensures 4 <= result
  ensures result <= 6
//== solution
method solve(m: i64, d: i64) returns (result: i64)
  requires 1 <= m
  requires m <= 12
  requires 1 <= d
  requires d <= 7
  ensures result == columns_needed(m, d)
  ensures 4 <= result
  ensures result <= 6
{
  var days := 31;
  if m == 2 {
    days := 28;
  }
  if m == 4 || m == 6 || m == 9 || m == 11 {
    days := 30;
  }
  assert days == days_in_month(m);
  result := 1 + ((d - 1) + days - 1) / 7;
}
