//== preamble
ghost function min(a: int, b: int): int
{
  if a <= b then a else b
}

ghost function max_tables(r: int, g: int, b: int): int
  requires (r >= 0 && g >= 0) && b >= 0
{
  min(min(min((r + g + b) / 3, r + g), r + b), g + b)
}
//== signature
method solve(r: i64, g: i64, b: i64) returns (result: i64)
  requires r >= 0
  requires g >= 0
  requires b >= 0
  requires in_i64(r + g + b)
  ensures result == max_tables(r, g, b)
  ensures result >= 0
//== solution
method solve(r: i64, g: i64, b: i64) returns (result: i64)
  requires r >= 0
  requires g >= 0
  requires b >= 0
  requires in_i64(r + g + b)
  ensures result == max_tables(r, g, b)
  ensures result >= 0
{
  var m := (r + g + b) / 3;
  if r + g < m {
    m := r + g;
  }
  if r + b < m {
    m := r + b;
  }
  if g + b < m {
    m := g + b;
  }
  result := m;
}
