// intent: Given N integers, find the minimum cost to make all integers equal by transforming some of them. Each integer can be transformed at most once. The cost of transforming integer x to integer y is (x-y)².
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0591 (apps apps_test_4482; MIT), solved by 6 of 9 models
//== preamble
ghost function sum_squares(p: int, a: seq<int>): int
{
    if |a| == 0 then 0
    else (p - a[0]) * (p - a[0]) + sum_squares(p, a[1..])
}

ghost predicate ValidInput(n: int, a: seq<int>)
{
    n >= 1 && n <= 100 && |a| == n && 
    forall i :: 0 <= i < |a| ==> -100 <= a[i] <= 100
}

ghost predicate IsOptimalCost(result: int, a: seq<int>)
{
    result >= 0 &&
    exists p :: -100 <= p <= 100 && result == sum_squares(p, a) &&
    forall p :: -100 <= p <= 100 ==> result <= sum_squares(p, a)
}
//== signature
method solve(n: int, a: seq<int>) returns (result: int)
    requires ValidInput(n, a)
    ensures IsOptimalCost(result, a)
//== solution
// none in vericoding's repository
