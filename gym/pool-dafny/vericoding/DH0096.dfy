//== preamble
ghost predicate is_prime_pure(n: int)
{
  n >= 2 && forall k: int :: (2 <= k && k < n) ==> n % k != 0
}

ghost function sum_of_digits_pure(n: int): int
  requires n >= 0
  decreases n
{
  if n < 10 then n else n % 10 + sum_of_digits_pure(n / 10)
}
//== signature
method skjkasdkd(lst: vec<i64>) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |lst|) ==> lst[i] <= 30000
  ensures result >= 0
  ensures (forall x: int :: x in lst ==> !is_prime_pure(x)) ==> result == 0
  ensures (exists x: int :: x in lst && is_prime_pure(x)) ==> exists largest: int :: ((largest in lst && is_prime_pure(largest)) && (forall y: int :: (y in lst && is_prime_pure(y)) ==> y <= largest)) && result == sum_of_digits_pure(largest)
//== solution
method check_prime(m: int) returns (res: bool)
  requires m >= 2
  ensures res == is_prime_pure(m)
{
  var d := 2;
  while d < m
    invariant 2 <= d <= m
    invariant forall k: int :: (2 <= k && k < d) ==> m % k != 0
  {
    if m % d == 0 {
      return false;
    }
    d := d + 1;
  }
  return true;
}

method digits(m: int) returns (s: int)
  requires m >= 0
  ensures s == sum_of_digits_pure(m)
  ensures 0 <= s <= m
{
  s := 0;
  var r := m;
  while r >= 10
    invariant r >= 0 && s >= 0
    invariant s + r <= m
    invariant s + sum_of_digits_pure(r) == sum_of_digits_pure(m)
    decreases r
  {
    s := s + r % 10;
    r := r / 10;
  }
  s := s + r;
}

method skjkasdkd(lst: vec<i64>) returns (result: i64)
  requires forall i: int :: (0 <= i && i < |lst|) ==> lst[i] <= 30000
  ensures result >= 0
  ensures (forall x: int :: x in lst ==> !is_prime_pure(x)) ==> result == 0
  ensures (exists x: int :: x in lst && is_prime_pure(x)) ==> exists largest: int :: ((largest in lst && is_prime_pure(largest)) && (forall y: int :: (y in lst && is_prime_pure(y)) ==> y <= largest)) && result == sum_of_digits_pure(largest)
{
  var found := false;
  var best := 0;
  ghost var bi := 0;
  var i := 0;
  while i < |lst|
    invariant 0 <= i <= |lst|
    invariant !found ==> forall j: int :: 0 <= j < i ==> !is_prime_pure(lst[j])
    invariant found ==> 0 <= bi < i && lst[bi] == best
    invariant found ==> is_prime_pure(best)
    invariant found ==> forall j: int :: (0 <= j < i && is_prime_pure(lst[j])) ==> lst[j] <= best
  {
    var x := lst[i];
    if x >= 2 && (!found || x > best) {
      var p := check_prime(x);
      if p {
        best := x;
        found := true;
        bi := i;
      }
    }
    i := i + 1;
  }
  if found {
    assert best in lst;
    var s := digits(best);
    result := s;
  } else {
    result := 0;
  }
}
