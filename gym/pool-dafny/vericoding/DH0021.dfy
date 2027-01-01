//== preamble
//== signature
method largest_divisor(n: i64) returns (d: i64)
  requires n > 1
  requires n <= 100000
  ensures 1 <= d
  ensures d < n
  ensures n % d == 0
  ensures forall k: int :: d < k && k < n ==> n % k != 0
//== solution
method largest_divisor(n: i64) returns (d: i64)
  requires n > 1
  requires n <= 100000
  ensures 1 <= d
  ensures d < n
  ensures n % d == 0
  ensures forall k: int :: d < k && k < n ==> n % k != 0
{
  d := n - 1;
  while n % d != 0
    invariant 1 <= d < n
    invariant forall k: int :: d < k < n ==> n % k != 0
    decreases d
  {
    assert n % 1 == 0;
    d := d - 1;
  }
}
