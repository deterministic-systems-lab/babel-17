//== preamble
ghost predicate valid_input(n: int, m: int)
{
  n >= 0 && m >= 0
}

ghost function max_scc_groups(n: int, m: int): int
  requires valid_input(n, m)
{
  (if n < m / 2 then n else m / 2) + (m - (if n < m / 2 then n else m / 2) * 2) / 4
}
//== signature
method solve(n: i64, m: i64) returns (result: i64)
  requires n >= 0
  requires m >= 0
  ensures result >= 0
  ensures result == max_scc_groups(n, m)
//== solution
method solve(n: i64, m: i64) returns (result: i64)
  requires n >= 0
  requires m >= 0
  ensures result >= 0
  ensures result == max_scc_groups(n, m)
{
  var half := m / 2;
  var direct := if n < half then n else half;
  result := direct + (m - direct * 2) / 4;
}
