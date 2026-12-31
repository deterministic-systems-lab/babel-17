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
method sieve_of_eratosthenes(n: i64) returns (primes: vec<bool>)
  requires 0 <= n && n <= 100000
  requires n <= 350
  ensures |primes| == n
  ensures forall i: int :: 0 <= i < n ==> primes[i] == is_prime(i)
//== solution
method check_prime(m: i64) returns (res: bool)
  requires m >= 0
  ensures res == is_prime(m)
{
  if m < 2 {
    return false;
  }
  var d := 2;
  while d < m
    invariant 2 <= d <= m
    invariant forall k: int :: 1 < k < d ==> !divides(k, m)
  {
    if tmod(m, d) == 0 {
      assert divides(d, m);
      return false;
    }
    d := d + 1;
  }
  return true;
}

method sieve_of_eratosthenes(n: i64) returns (primes: vec<bool>)
  requires 0 <= n && n <= 100000
  requires n <= 350
  ensures |primes| == n
  ensures forall i: int :: 0 <= i < n ==> primes[i] == is_prime(i)
{
  primes := [];
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant |primes| == i
    invariant forall j: int :: 0 <= j < i ==> primes[j] == is_prime(j)
  {
    var p := check_prime(i);
    primes := primes + [p];
    i := i + 1;
  }
}
