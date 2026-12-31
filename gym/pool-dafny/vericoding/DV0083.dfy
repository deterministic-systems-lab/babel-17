//== preamble
//== signature
method is_divisible_by_11(n: i64) returns (result: bool)
  ensures result == (exists k: int :: k == tdiv(n, 11) && k * 11 == n)
//== solution
lemma tdiv_exact(n: int)
  ensures n % 11 == 0 <==> tdiv(n, 11) * 11 == n
{
  if n >= 0 {
    assert n == 11 * (n / 11) + n % 11;
  } else {
    var m := -n;
    assert m == 11 * (m / 11) + m % 11;
    assert tdiv(n, 11) * 11 == -(11 * (m / 11));
    assert n == 11 * (n / 11) + n % 11;
    if n % 11 == 0 {
      assert m == 11 * (-(n / 11));
      assert m / 11 == -(n / 11);
    }
    if tdiv(n, 11) * 11 == n {
      assert n == 11 * (-(m / 11));
      assert n / 11 == -(m / 11);
    }
  }
}

method is_divisible_by_11(n: i64) returns (result: bool)
  ensures result == (exists k: int :: k == tdiv(n, 11) && k * 11 == n)
{
  tdiv_exact(n);
  result := n % 11 == 0;
  if result {
    assert tdiv(n, 11) * 11 == n;
  }
}
