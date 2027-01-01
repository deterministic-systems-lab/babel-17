//== preamble
ghost function black_squares(n: int, a: int): int
  requires (1 <= n && n <= 100) && (0 <= a && a <= n * n)
{
  n * n - a
}
//== signature
method calculate_black_squares(n: i64, a: i64) returns (black_count: i64)
  requires 1 <= n
  requires n <= 100
  requires 0 <= a
  requires a <= n * n
  ensures black_count == black_squares(n, a)
  ensures black_count >= 0
//== solution
method calculate_black_squares(n: i64, a: i64) returns (black_count: i64)
  requires 1 <= n
  requires n <= 100
  requires 0 <= a
  requires a <= n * n
  ensures black_count == black_squares(n, a)
  ensures black_count >= 0
{
  assert n * n <= 100 * 100 by {
    assert n * n <= n * 100;
    assert n * 100 <= 100 * 100;
  }
  black_count := n * n - a;
}
