//== preamble
ghost function min(a: int, b: int): int
{
  if a <= b then a else b
}

ghost function optimal_moves(n: int, k: int): int
  requires (2 <= n && n <= 5000) && (1 <= k && k <= n)
{
  if k == 1 || k == n then 3 * n else 3 * n + min(k - 1, n - k)
}
//== signature
method minimum_moves(n: i64, k: i64) returns (result: i64)
  requires 2 <= n
  requires n <= 5000
  requires 1 <= k
  requires k <= n
  ensures result == optimal_moves(n, k)
  ensures result > 0
//== solution
method minimum_moves(n: i64, k: i64) returns (result: i64)
  requires 2 <= n
  requires n <= 5000
  requires 1 <= k
  requires k <= n
  ensures result == optimal_moves(n, k)
  ensures result > 0
{
  if k - 1 <= n - k {
    result := 3 * n + (k - 1);
  } else {
    result := 3 * n + (n - k);
  }
}
