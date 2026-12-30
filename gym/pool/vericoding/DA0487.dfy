// intent: Given 16 facts with numerical claims, determine whether each fact is true (1) or false (0) in reality. Each fact is numbered from 1 to 16 based on order of appearance. Input n specifies which fact to check.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0487 (apps apps_test_4188; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(n: int)
{
    1 <= n <= 16
}

ghost function FactTruthValues(): seq<int>
{
    [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0]
}

ghost predicate ValidOutput(result: int)
{
    result == 0 || result == 1
}

ghost function ExpectedOutput(n: int): int
    requires ValidInput(n)
{
    FactTruthValues()[n - 1]
}
//== signature
method solve(n: int) returns (result: int)
    requires ValidInput(n)
    ensures ValidOutput(result)
    ensures result == ExpectedOutput(n)
//== solution
method solve(n: int) returns (result: int)
    requires ValidInput(n)
    ensures ValidOutput(result)
    ensures result == ExpectedOutput(n)

{
    result := FactTruthValues()[n - 1];
}
