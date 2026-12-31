//== preamble
ghost predicate divides(d: int, n: int)
  requires d != 0
{
  tmod(n, d) == 0
}

ghost predicate is_prime(n: int)
{
  n > 1 && (forall d: int :: 1 < d < n ==> !divides(d, n))
}
//== signature
method check_prime(n: i64) returns (res: bool)
  requires n >= 0
  requires n <= 100000
  ensures res == is_prime(n)
//== solution
method check_prime(n: i64) returns (res: bool)
  requires n >= 0
  requires n <= 100000
  ensures res == is_prime(n)
{
  if n < 2 {
    return false;
  }
  var d := 2;
  while d < n
    invariant 2 <= d <= n
    invariant forall k: int :: 1 < k < d ==> !divides(k, n)
  {
    if tmod(n, d) == 0 {
      assert divides(d, n);
      return false;
    }
    d := d + 1;
  }
  return true;
}
