// intent: Given an N×N grid with N² total squares where A squares are painted white, determine how many squares are painted black (N² - A).
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0615 (apps apps_test_4545; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(N: int, A: int)
{
    1 <= N <= 100 && 0 <= A <= N * N
}

ghost function BlackSquares(N: int, A: int): int
    requires ValidInput(N, A)
{
    N * N - A
}

ghost predicate ValidOutput(N: int, A: int, result: int)
    requires ValidInput(N, A)
{
    result == BlackSquares(N, A) && result >= 0
}
//== signature
method CalculateBlackSquares(N: int, A: int) returns (blackSquares: int)
    requires ValidInput(N, A)
    ensures ValidOutput(N, A, blackSquares)
//== solution
method CalculateBlackSquares(N: int, A: int) returns (blackSquares: int)
    requires ValidInput(N, A)
    ensures ValidOutput(N, A, blackSquares)

{
    blackSquares := N * N - A;
}
