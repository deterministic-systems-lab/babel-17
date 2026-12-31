//== preamble
ghost function int_to_digits_helper(x: int): seq<int>
  requires x > 0
  decreases x
{
  if x < 10 then [x] else int_to_digits_helper(x / 10) + [x % 10]
}

ghost function int_to_digits(x: int): seq<int>
  requires x >= 0
{
  if x == 0 then [0] else int_to_digits_helper(x)
}

ghost function digit_sum(digits: seq<int>): int
  decreases |digits|
{
  if |digits| == 0 then 0 else digits[0] + digit_sum(digits[1..])
}

ghost predicate valid_result(x: int, result: int)
  requires x >= 1
{
  (result > 0 && result <= x)
  && ((forall y: int :: 1 <= y && y <= x ==> digit_sum(int_to_digits(y)) <= digit_sum(int_to_digits(result)))
      && (forall y: int :: (1 <= y && y <= x) && digit_sum(int_to_digits(y)) == digit_sum(int_to_digits(result)) ==> y <= result))
}
//== signature
method solve(x: i64) returns (result: i64)
  requires x >= 1
  requires x <= 40000
  ensures valid_result(x, result)
//== solution
ghost function rest(r: int): int
  requires r >= 0
{
  if r == 0 then 0 else digit_sum(int_to_digits_helper(r))
}

lemma unit_sum(d: int)
  ensures digit_sum([d]) == d
{
  assert [d][1..] == [];
}

lemma concat_sum(a: seq<int>, b: seq<int>)
  ensures digit_sum(a + b) == digit_sum(a) + digit_sum(b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    concat_sum(a[1..], b);
    assert (a + b)[1..] == a[1..] + b;
  }
}

lemma ds_step(r: int)
  requires r >= 1
  ensures rest(r) == r % 10 + rest(r / 10)
{
  if r < 10 {
    unit_sum(r);
  } else {
    unit_sum(r % 10);
    concat_sum(int_to_digits_helper(r / 10), [r % 10]);
  }
}

method digits_of(v: int) returns (s: int)
  requires v >= 1
  ensures s == digit_sum(int_to_digits(v))
{
  s := 0;
  var r := v;
  while r > 0
    invariant r >= 0
    invariant s + rest(r) == digit_sum(int_to_digits(v))
    decreases r
  {
    ds_step(r);
    s := s + r % 10;
    r := r / 10;
  }
}

method solve(x: i64) returns (result: i64)
  requires x >= 1
  requires x <= 40000
  ensures valid_result(x, result)
{
  var best_y := 1;
  var best_s := 1;
  unit_sum(1);
  assert int_to_digits(1) == [1];
  var i := 2;
  while i <= x
    invariant 2 <= i <= x + 1
    invariant 1 <= best_y < i
    invariant best_s == digit_sum(int_to_digits(best_y))
    invariant forall y: int :: 1 <= y < i ==> digit_sum(int_to_digits(y)) <= best_s
    invariant forall y: int :: 1 <= y < i && digit_sum(int_to_digits(y)) == best_s ==> y <= best_y
  {
    var s := digits_of(i);
    if s >= best_s {
      best_y := i;
      best_s := s;
    }
    i := i + 1;
  }
  result := best_y;
}
