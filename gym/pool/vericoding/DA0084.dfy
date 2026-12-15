// intent: Find the minimum distance Winnie-the-Pooh must travel to have n meals. Winnie starts at Rabbit's house and has his first meal there. There are 3 houses: Rabbit, Owl, and Eeyore, forming a triangle. Distances: Rabbit↔Owl = a meters, Rabbit↔Eeyore = b meters, Owl↔Eeyore = c meters. After each meal, Winnie must leave the current house and go to one of the two adjacent houses. He needs n meals total, so he makes (n-1) moves. Find the minimum total distance for all moves.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0084 (apps apps_test_461; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int, a: int, b: int, c: int)
{
  1 <= n <= 100 && 1 <= a <= 100 && 1 <= b <= 100 && 1 <= c <= 100
}

ghost function MinDistance(n: int, a: int, b: int, c: int): int
  requires ValidInput(n, a, b, c)
  ensures MinDistance(n, a, b, c) >= 0
  ensures n == 1 ==> MinDistance(n, a, b, c) == 0
{
  if n == 1 then 0
  else (n - 1) * min(a, b)
}

ghost function min(x: int, y: int): int
{
  if x <= y then x else y
}

ghost function max(x: int, y: int): int
{
  if x >= y then x else y
}
//== signature
method solve(n: int, a: int, b: int, c: int) returns (result: int)
  requires ValidInput(n, a, b, c)
  ensures result >= 0
  ensures n == 1 ==> result == 0
  ensures result <= (n-1) * max(a, max(b, c))
  ensures result == MinDistance(n, a, b, c)
//== solution
method solve(n: int, a: int, b: int, c: int) returns (result: int)
  requires ValidInput(n, a, b, c)
  ensures result >= 0
  ensures n == 1 ==> result == 0
  ensures result <= (n-1) * max(a, max(b, c))
  ensures result == MinDistance(n, a, b, c)

{
  if n == 1 {
    result := 0;
  } else {
    result := (n - 1) * min(a, b);
  }
}
