//== preamble
ghost predicate has_no_even_digit(n: int)
  decreases n
{
  n >= 0 && ((n < 10 && n % 2 == 1) || (n % 2 == 1 && has_no_even_digit(n / 10)))
}
//== signature
method unique_digits(x: vec<i64>) returns (result: vec<i64>)
  ensures forall i: int :: (0 <= i && i < |result|) ==> has_no_even_digit(result[i])
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] <= result[j]
  ensures forall e: int :: (e in x && has_no_even_digit(e)) ==> e in result
  ensures forall e: int :: e in result ==> e in x
  ensures forall e: int :: e in result ==> multiset(result)[e] == multiset(x)[e]
//== solution
// the port's second spec, odd_digits_only, and its def
method odd_digits_only(n: i64) returns (b: bool)
  ensures b == has_no_even_digit(n)
{
  if n < 0 {
    return false;
  }
  var m: int := n;
  while m >= 10
    invariant m >= 0
    invariant has_no_even_digit(n) == has_no_even_digit(m)
    decreases m
  {
    if m % 2 != 1 {
      return false;
    }
    m := m / 10;
  }
  return m % 2 == 1;
}

// insertion sort by adjacent swaps
method sort_all(a: vec<i64>) returns (r: vec<i64>)
  ensures |r| == |a|
  ensures sorted(r)
  ensures multiset(r) == multiset(a)
{
  var v: seq<i64> := a;
  var i := 0;
  while i < |v|
    invariant 0 <= i <= |v|
    invariant |v| == |a|
    invariant forall p: int, q: int :: 0 <= p < q < i ==> v[p] <= v[q]
    invariant multiset(v) == multiset(a)
    decreases |v| - i
  {
    var j := i;
    while j > 0 && v[j - 1] > v[j]
      invariant 0 <= j <= i
      invariant |v| == |a|
      invariant multiset(v) == multiset(a)
      invariant forall p: int, q: int :: 0 <= p < q <= i && q != j ==> v[p] <= v[q]
      invariant forall q: int :: j < q <= i ==> v[j] <= v[q]
      decreases j
    {
      var tmp := v[j - 1];
      v := v[j - 1 := v[j]][j := tmp];
      j := j - 1;
    }
    i := i + 1;
  }
  r := v;
}

method unique_digits(x: vec<i64>) returns (result: vec<i64>)
  ensures forall i: int :: (0 <= i && i < |result|) ==> has_no_even_digit(result[i])
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] <= result[j]
  ensures forall e: int :: (e in x && has_no_even_digit(e)) ==> e in result
  ensures forall e: int :: e in result ==> e in x
  ensures forall e: int :: e in result ==> multiset(result)[e] == multiset(x)[e]
{
  // v keeps x's elements with no even digit, in x's order; then it's sorted
  var v: seq<i64> := [];
  var i := 0;
  while i < |x|
    invariant 0 <= i <= |x|
    invariant |v| <= i
    invariant forall e: int :: e in v ==> has_no_even_digit(e)
    invariant forall e: int :: multiset(v)[e] == (if has_no_even_digit(e) then multiset(x[..i])[e] else 0)
    decreases |x| - i
  {
    var ok := odd_digits_only(x[i]);
    assert x[..i + 1] == x[..i] + [x[i]];
    if ok {
      v := v + [x[i]];
    }
    i := i + 1;
  }
  assert x[..i] == x;
  result := sort_all(v);
  forall e: int | e in result
    ensures has_no_even_digit(e)
  {
    assert e in multiset(v);
  }
}
