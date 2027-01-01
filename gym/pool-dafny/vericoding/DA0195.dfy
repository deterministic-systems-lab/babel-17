//== preamble
ghost function number_to_digits_helper(n: int, acc: seq<int>): seq<int>
  requires n >= 0
  decreases n
{
  if n == 0 then acc else number_to_digits_helper(n / 10, [n % 10] + acc)
}

ghost function number_to_digits(n: int): seq<int>
{
  if n == 0 then [0]
  else if n > 0 then number_to_digits_helper(n, [])
  else number_to_digits_helper(-n, [])
}

ghost predicate all_distinct(digits: seq<int>)
{
  forall i: int, j: int :: ((0 <= i && i < j) && j < |digits|) ==> digits[i] != digits[j]
}

ghost predicate has_distinct_digits(n: int)
{
  all_distinct(number_to_digits(n))
}
//== signature
method solve(y: i64) returns (result: i64)
  requires 1000 <= y && y <= 9000
  ensures result > y
  ensures has_distinct_digits(result)
  ensures forall n: int :: (y < n && n < result) ==> !has_distinct_digits(n)
//== solution
lemma digits4(c: int)
  requires 1000 <= c <= 9999
  ensures number_to_digits(c) == [c / 1000, (c / 100) % 10, (c / 10) % 10, c % 10]
{
  var c1, c2, c3 := c / 10, c / 100, c / 1000;
  assert c1 / 10 == c2 && c2 / 10 == c3 && c3 / 10 == 0;
  assert c1 % 10 == (c / 10) % 10 && c2 % 10 == (c / 100) % 10 && c3 % 10 == c3;
  calc {
    number_to_digits(c);
    number_to_digits_helper(c, []);
    number_to_digits_helper(c1, [c % 10] + []);
    { assert [c % 10] + [] == [c % 10]; }
    number_to_digits_helper(c1, [c % 10]);
    number_to_digits_helper(c2, [c1 % 10] + [c % 10]);
    { assert [c1 % 10] + [c % 10] == [c1 % 10, c % 10]; }
    number_to_digits_helper(c2, [c1 % 10, c % 10]);
    number_to_digits_helper(c3, [c2 % 10] + [c1 % 10, c % 10]);
    { assert [c2 % 10] + [c1 % 10, c % 10] == [c2 % 10, c1 % 10, c % 10]; }
    number_to_digits_helper(c3, [c2 % 10, c1 % 10, c % 10]);
    number_to_digits_helper(0, [c3 % 10] + [c2 % 10, c1 % 10, c % 10]);
    { assert [c3 % 10] + [c2 % 10, c1 % 10, c % 10] == [c3 % 10, c2 % 10, c1 % 10, c % 10]; }
    [c3 % 10, c2 % 10, c1 % 10, c % 10];
    [c3, c2 % 10, c1 % 10, c % 10];
  }
}

lemma distinct_four(s: seq<int>)
  requires |s| == 4
  ensures all_distinct(s) <==> (s[0] != s[1] && s[0] != s[2] && s[0] != s[3] && s[1] != s[2] && s[1] != s[3] && s[2] != s[3])
{
}

function distinct4(c: int): bool
  requires 1000 <= c <= 9999
  ensures distinct4(c) == has_distinct_digits(c)
{
  digits4(c);
  distinct_four(number_to_digits(c));
  var a, b, d, e := c / 1000, (c / 100) % 10, (c / 10) % 10, c % 10;
  a != b && a != d && a != e && b != d && b != e && d != e
}

method solve(y: i64) returns (result: i64)
  requires 1000 <= y && y <= 9000
  ensures result > y
  ensures has_distinct_digits(result)
  ensures forall n: int :: (y < n && n < result) ==> !has_distinct_digits(n)
{
  assert distinct4(9876);
  var c: int := y;
  var found := false;
  while !found
    invariant y <= c <= 9876
    invariant !found ==> c < 9876
    invariant found ==> c > y && has_distinct_digits(c)
    invariant !found && c > y ==> !has_distinct_digits(c)
    invariant forall m: int :: y < m < c ==> !has_distinct_digits(m)
    decreases 9876 - c
  {
    c := c + 1;
    found := distinct4(c);
  }
  result := c;
}
