//== preamble
ghost predicate no_even_in_range(x: int, y: int)
{
  forall i: int :: (x <= i && i <= y) ==> tmod(i, 2) != 0
}

ghost predicate is_largest_even_in_range(x: int, y: int, result: int)
{
  (tmod(result, 2) == 0 && (x <= result && result <= y))
  && (forall i: int :: ((result < i && (x <= i && i <= y)) && tmod(i, 2) == 0) ==> i <= result)
}

ghost predicate correct_result(x: int, y: int, result: int)
{
  if x > y then
    result == -1
  else
    (result == -1 && no_even_in_range(x, y)) || is_largest_even_in_range(x, y, result)
}
//== signature
method choose_num(x: i64, y: i64) returns (result: i64)
  requires x > 0
  requires y > 0
  ensures correct_result(x, y, result)
//== solution
lemma tmod2(i: int)
  requires i >= 0
  ensures tmod(i, 2) == i % 2
{
}

method choose_num(x: i64, y: i64) returns (result: i64)
  requires x > 0
  requires y > 0
  ensures correct_result(x, y, result)
{
  if x > y {
    return -1;
  }
  tmod2(y);
  if y % 2 == 0 {
    return y;
  }
  if x == y {
    return -1;
  }
  tmod2(y - 1);
  return y - 1;
}
