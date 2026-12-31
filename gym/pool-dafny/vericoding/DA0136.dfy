//== preamble
ghost predicate valid_position(r: int, c: int)
{
  (1 <= r && r <= 8) && (1 <= c && c <= 8)
}

ghost function rook_moves(r1: int, c1: int, r2: int, c2: int): int
  requires valid_position(r1, c1) && valid_position(r2, c2)
{
  if r1 == r2 && c1 == c2 then 0
  else if r1 == r2 || c1 == c2 then 1 else 2
}

ghost function bishop_moves(r1: int, c1: int, r2: int, c2: int): int
  requires valid_position(r1, c1) && valid_position(r2, c2)
{
  if r1 == r2 && c1 == c2 then 0
  else if (if r1 >= r2 then r1 - r2 else r2 - r1) == (if c1 >= c2 then c1 - c2 else c2 - c1) then 1
  else if (r1 + c1) % 2 == (r2 + c2) % 2 then 2 else 0
}

ghost function king_moves(r1: int, c1: int, r2: int, c2: int): int
  requires valid_position(r1, c1) && valid_position(r2, c2)
{
  if (if r1 >= r2 then r1 - r2 else r2 - r1) >= (if c1 >= c2 then c1 - c2 else c2 - c1)
  then (if r1 >= r2 then r1 - r2 else r2 - r1)
  else (if c1 >= c2 then c1 - c2 else c2 - c1)
}

ghost predicate valid_result(result: seq<int>, r1: int, c1: int, r2: int, c2: int)
  requires valid_position(r1, c1) && valid_position(r2, c2)
{
  |result| == 3
  && (result[0] == rook_moves(r1, c1, r2, c2)
  && (result[1] == bishop_moves(r1, c1, r2, c2)
  && result[2] == king_moves(r1, c1, r2, c2)))
}
//== signature
method solve(r1: i64, c1: i64, r2: i64, c2: i64) returns (result: vec<i64>)
  requires 1 <= r1
  requires r1 <= 8
  requires 1 <= c1
  requires c1 <= 8
  requires 1 <= r2
  requires r2 <= 8
  requires 1 <= c2
  requires c2 <= 8
  ensures valid_result(result, r1, c1, r2, c2)
//== solution
method solve(r1: i64, c1: i64, r2: i64, c2: i64) returns (result: vec<i64>)
  requires 1 <= r1
  requires r1 <= 8
  requires 1 <= c1
  requires c1 <= 8
  requires 1 <= r2
  requires r2 <= 8
  requires 1 <= c2
  requires c2 <= 8
  ensures valid_result(result, r1, c1, r2, c2)
{
  var rd := if r1 >= r2 then r1 - r2 else r2 - r1;
  var cd := if c1 >= c2 then c1 - c2 else c2 - c1;
  var same := r1 == r2 && c1 == c2;
  var rook := if same then 0 else if r1 == r2 || c1 == c2 then 1 else 2;
  var bishop := if same then 0 else if rd == cd then 1 else if (r1 + c1) % 2 == (r2 + c2) % 2 then 2 else 0;
  var king := if rd >= cd then rd else cd;
  result := [rook, bishop, king];
}
