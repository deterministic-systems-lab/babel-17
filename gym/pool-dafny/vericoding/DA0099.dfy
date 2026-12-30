//== preamble
ghost function pos1(a: int, b: int, c: int): int
{
  if a <= b && a <= c then a else if b <= a && b <= c then b else c
}

ghost function pos2(a: int, b: int, c: int): int
{
  if a <= b && a <= c then
    (if b <= c then b else c)
  else if b <= a && b <= c then
    (if a <= c then a else c)
  else
    (if a <= b then a else b)
}

ghost function pos3(a: int, b: int, c: int): int
{
  if a <= b && a <= c then
    (if b <= c then c else b)
  else if b <= a && b <= c then
    (if a <= c then c else a)
  else
    (if a <= b then b else a)
}
//== signature
method solve(a: i64, b: i64, c: i64, d: i64) returns (result: i64)
  requires 1 <= a && a <= 1000000000
  requires 1 <= b && b <= 1000000000
  requires 1 <= c && c <= 1000000000
  requires 1 <= d && d <= 1000000000
  ensures result >= 0
  ensures result == (if d > pos2(a, b, c) - pos1(a, b, c) then d - (pos2(a, b, c) - pos1(a, b, c)) else 0)
                    + (if d > pos3(a, b, c) - pos2(a, b, c) then d - (pos3(a, b, c) - pos2(a, b, c)) else 0)
//== solution
method solve(a: i64, b: i64, c: i64, d: i64) returns (result: i64)
  requires 1 <= a && a <= 1000000000
  requires 1 <= b && b <= 1000000000
  requires 1 <= c && c <= 1000000000
  requires 1 <= d && d <= 1000000000
  ensures result >= 0
  ensures result == (if d > pos2(a, b, c) - pos1(a, b, c) then d - (pos2(a, b, c) - pos1(a, b, c)) else 0)
                    + (if d > pos3(a, b, c) - pos2(a, b, c) then d - (pos3(a, b, c) - pos2(a, b, c)) else 0)
{
  var lo := if a <= b && a <= c then a else if b <= a && b <= c then b else c;
  var mid := if a <= b && a <= c then (if b <= c then b else c)
             else if b <= a && b <= c then (if a <= c then a else c)
             else (if a <= b then a else b);
  var hi := if a <= b && a <= c then (if b <= c then c else b)
            else if b <= a && b <= c then (if a <= c then c else a)
            else (if a <= b then b else a);
  var g1 := mid - lo;
  var g2 := hi - mid;
  var e1 := if d > g1 then d - g1 else 0;
  var e2 := if d > g2 then d - g2 else 0;
  result := e1 + e2;
}
