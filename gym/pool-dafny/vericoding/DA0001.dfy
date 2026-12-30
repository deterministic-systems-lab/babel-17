//== preamble
ghost predicate no_tabs_to_close(l: int, r: int, n: int)
{
  l == 1 && r == n
}

ghost predicate only_close_right(l: int, r: int, n: int)
{
  l == 1 && r < n
}

ghost predicate only_close_left(l: int, r: int, n: int)
{
  l > 1 && r == n
}

ghost predicate close_both_sides(l: int, r: int, n: int)
{
  l > 1 && r < n
}

ghost function abs(x: int): int
{
  if x >= 0 then x else -x
}
//== signature
method solve(n: i64, pos: i64, l: i64, r: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires 1 <= pos
  requires pos <= n
  requires 1 <= l
  requires l <= r
  requires r <= n
  ensures result >= 0
  ensures no_tabs_to_close(l, r, n) ==> result == 0
  ensures only_close_right(l, r, n) ==> result == abs(pos - r) + 1
  ensures only_close_left(l, r, n) ==> result == abs(pos - l) + 1
  ensures (close_both_sides(l, r, n) && (l <= pos && pos <= r)) && pos - l < r - pos ==> result == (pos - l) + 1 + (r - l) + 1
  ensures (close_both_sides(l, r, n) && (l <= pos && pos <= r)) && pos - l >= r - pos ==> result == (r - pos) + 1 + (r - l) + 1
  ensures close_both_sides(l, r, n) && pos > r ==> result == (pos - r) + 1 + (r - l) + 1
  ensures close_both_sides(l, r, n) && pos < l ==> result == (l - pos) + 1 + (r - l) + 1
  ensures result <= 2 * n
//== solution
method solve(n: i64, pos: i64, l: i64, r: i64) returns (result: i64)
  requires 1 <= n
  requires n <= 100
  requires 1 <= pos
  requires pos <= n
  requires 1 <= l
  requires l <= r
  requires r <= n
  ensures result >= 0
  ensures no_tabs_to_close(l, r, n) ==> result == 0
  ensures only_close_right(l, r, n) ==> result == abs(pos - r) + 1
  ensures only_close_left(l, r, n) ==> result == abs(pos - l) + 1
  ensures (close_both_sides(l, r, n) && (l <= pos && pos <= r)) && pos - l < r - pos ==> result == (pos - l) + 1 + (r - l) + 1
  ensures (close_both_sides(l, r, n) && (l <= pos && pos <= r)) && pos - l >= r - pos ==> result == (r - pos) + 1 + (r - l) + 1
  ensures close_both_sides(l, r, n) && pos > r ==> result == (pos - r) + 1 + (r - l) + 1
  ensures close_both_sides(l, r, n) && pos < l ==> result == (l - pos) + 1 + (r - l) + 1
  ensures result <= 2 * n
{
  if l == 1 && r == n {
    return 0;
  }
  if l == 1 {
    if pos >= r {
      return pos - r + 1;
    }
    return r - pos + 1;
  }
  if r == n {
    if pos >= l {
      return pos - l + 1;
    }
    return l - pos + 1;
  }
  if pos < l {
    return (l - pos) + 1 + (r - l) + 1;
  }
  if pos > r {
    return (pos - r) + 1 + (r - l) + 1;
  }
  if pos - l < r - pos {
    return (pos - l) + 1 + (r - l) + 1;
  }
  return (r - pos) + 1 + (r - l) + 1;
}
