//== preamble
//== signature
method sum_of_squares_of_first_n_odd_numbers(n: i64) returns (result: i64)
  requires n >= 0
  requires in_i64((n * (2 * n - 1)) * (2 * n + 1))
  ensures result >= 0
  ensures result == ((n * (2 * n - 1)) * (2 * n + 1)) / 3
//== solution
lemma product_nonneg(n: int)
  requires n >= 0
  ensures (n * (2 * n - 1)) * (2 * n + 1) >= 0
{
  if n > 0 {
    var a := n * (2 * n - 1);
    assert a >= 0;
    assert a * (2 * n + 1) >= 0;
  }
}

method sum_of_squares_of_first_n_odd_numbers(n: i64) returns (result: i64)
  requires n >= 0
  requires in_i64((n * (2 * n - 1)) * (2 * n + 1))
  ensures result >= 0
  ensures result == ((n * (2 * n - 1)) * (2 * n + 1)) / 3
{
  var p: int := (n * (2 * n - 1)) * (2 * n + 1);
  product_nonneg(n);
  assert p / 3 <= p;
  result := p / 3;
}
