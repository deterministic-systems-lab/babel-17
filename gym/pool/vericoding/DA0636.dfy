// intent: Find the minimum time needed for a kangaroo to reach position X on a number line. The kangaroo starts at position 0 at time 0. At each time step i (i = 1, 2, 3, ...), the kangaroo can stay at current position or jump exactly i units left or right.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0636 (apps apps_test_4585; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(x: int)
{
  x >= 1
}

ghost function TriangularNumber(n: int): int
  requires n >= 0
{
  n * (n + 1) / 2
}

ghost predicate IsMinimalTime(t: int, x: int)
  requires x >= 1
{
  t >= 1 && 
  TriangularNumber(t) >= x &&
  (t == 1 || TriangularNumber(t - 1) < x)
}
//== signature
method solve(x: int) returns (result: int)
  requires ValidInput(x)
  ensures IsMinimalTime(result, x)
//== solution
lemma TriangularNumberIncreases(n: int)
  requires n >= 0
  ensures TriangularNumber(n + 1) > TriangularNumber(n)
{
  // TriangularNumber(n+1) = (n+1)*(n+2)/2
  // TriangularNumber(n) = n*(n+1)/2
  // Difference = (n+1)*(n+2)/2 - n*(n+1)/2 = (n+1)*((n+2) - n)/2 = (n+1)
  assert TriangularNumber(n + 1) - TriangularNumber(n) == n + 1;
}

lemma TriangularNumberMonotonic(a: int, b: int)
  requires 0 <= a < b
  ensures TriangularNumber(a) < TriangularNumber(b)
  decreases b - a
{
  if a + 1 == b {
    TriangularNumberIncreases(a);
  } else {
    TriangularNumberIncreases(a);
    TriangularNumberMonotonic(a + 1, b);
  }
}

method solve(x: int) returns (result: int)
  requires ValidInput(x)
  ensures IsMinimalTime(result, x)

{
  var t := 1;
  
  while TriangularNumber(t) < x
    invariant t >= 1
    invariant forall i :: 1 <= i < t ==> TriangularNumber(i) < x
  {
    t := t + 1;
  }
  
  result := t;
}
