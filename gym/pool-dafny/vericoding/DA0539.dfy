//== preamble
ghost predicate valid_input(a: int, p: int)
{
  (0 <= a && a <= 100) && (0 <= p && p <= 100)
}

ghost function total_pieces(a: int, p: int): int
  requires valid_input(a, p)
{
  a * 3 + p
}

ghost function max_pies(a: int, p: int): int
  requires valid_input(a, p)
{
  total_pieces(a, p) / 2
}
//== signature
method calculate_max_pies(a: i64, p: i64) returns (pies: i64)
  requires 0 <= a
  requires a <= 100
  requires 0 <= p
  requires p <= 100
  ensures pies == max_pies(a, p)
  ensures pies >= 0
  ensures pies == (a * 3 + p) / 2
//== solution
method calculate_max_pies(a: i64, p: i64) returns (pies: i64)
  requires 0 <= a
  requires a <= 100
  requires 0 <= p
  requires p <= 100
  ensures pies == max_pies(a, p)
  ensures pies >= 0
  ensures pies == (a * 3 + p) / 2
{
  pies := (a * 3 + p) / 2;
}
