//== preamble
ghost function max_of3(r: int, g: int, b: int): int
{
  if r >= g && r >= b then r else if g >= r && g >= b then g else b
}

ghost predicate can_arrange(r: int, g: int, b: int)
  requires (r >= 1 && g >= 1) && b >= 1
{
  2 * max_of3(r, g, b) <= r + g + b + 1
}
//== signature
method check_lamp_arrangement(r: i64, g: i64, b: i64) returns (result: bool)
  requires r >= 1
  requires g >= 1
  requires b >= 1
  requires in_i64(r + g + b + 1)
  requires in_i64(2 * max_of3(r, g, b))
  ensures result == can_arrange(r, g, b)
//== solution
method check_lamp_arrangement(r: i64, g: i64, b: i64) returns (result: bool)
  requires r >= 1
  requires g >= 1
  requires b >= 1
  requires in_i64(r + g + b + 1)
  requires in_i64(2 * max_of3(r, g, b))
  ensures result == can_arrange(r, g, b)
{
  var m := if r >= g && r >= b then r else if g >= r && g >= b then g else b;
  var total := r + g + b;
  result := 2 * m <= total + 1;
}
