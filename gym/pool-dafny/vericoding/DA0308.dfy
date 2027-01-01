//== preamble
ghost function max_sum(n: int): int
  requires n >= 1
{
  n * (n - 1) / 2
}
//== signature
method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 3037000500
  ensures result == max_sum(n)
//== solution
lemma mul_le(a: int, b: int, c: int)
  requires 0 <= a <= b && 0 <= c
  ensures 0 <= a * c <= b * c
{
}

lemma product_bounds(n: int)
  requires 1 <= n <= 3037000500
  ensures 0 <= n * (n - 1) <= 3037000500 * 3037000500
{
  mul_le(n - 1, 3037000500, n);
  mul_le(n, 3037000500, 3037000500);
}

method solve(n: i64) returns (result: i64)
  requires n >= 1
  requires n <= 3037000500
  ensures result == max_sum(n)
{
  product_bounds(n);
  result := n * (n - 1) / 2;
}
