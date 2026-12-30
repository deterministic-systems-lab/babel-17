// intent: Given the number of lemons (a), apples (b), and pears (c), find the maximum total number of fruits that can be used to make a compote following the recipe ratio of 1:2:4 (lemons:apples:pears). Fruits must be used whole and cannot be cut or broken. If no complete recipe units can be made, output 0.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0036 (apps apps_test_157; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(a: int, b: int, c: int)
{
    1 <= a <= 1000 && 1 <= b <= 1000 && 1 <= c <= 1000
}

ghost function MaxRecipeUnits(a: int, b: int, c: int): int
{
    min(a, min(b / 2, c / 4))
}

ghost function TotalFruitsUsed(units: int): int
{
    units * 7
}
//== signature
method solve(a: int, b: int, c: int) returns (result: int)
    requires ValidInput(a, b, c)
    ensures result == TotalFruitsUsed(MaxRecipeUnits(a, b, c))
    ensures result >= 0
//== solution
function min(x: int, y: int): int
{
    if x <= y then x else y
}

method solve(a: int, b: int, c: int) returns (result: int)
    requires ValidInput(a, b, c)
    ensures result == TotalFruitsUsed(MaxRecipeUnits(a, b, c))
    ensures result >= 0

{
    var units := min(a, min(b / 2, c / 4));
    result := units * 7;
}
