// intent: Calculate the remaining area of a rectangular farm after placing one vertical road and one horizontal road, each 1 yard wide, that span the entire width/height.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0585 (apps apps_test_4465; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidFarmDimensions(a: int, b: int)
{
    a >= 2 && b >= 2 && a <= 100 && b <= 100
}

ghost function RemainingFarmArea(a: int, b: int): int
    requires ValidFarmDimensions(a, b)
{
    a * b - a - b + 1
}
//== signature
method solve(a: int, b: int) returns (result: int)
    requires ValidFarmDimensions(a, b)
    ensures result == RemainingFarmArea(a, b)
    ensures result >= 0
//== solution
lemma RemainingFarmAreaNonNegative(a: int, b: int)
    requires ValidFarmDimensions(a, b)
    ensures RemainingFarmArea(a, b) >= 0
{
    // RemainingFarmArea(a, b) = a * b - a - b + 1
    //                         = a * (b - 1) - b + 1
    //                         = a * (b - 1) - (b - 1)
    //                         = (a - 1) * (b - 1)
    
    assert RemainingFarmArea(a, b) == (a - 1) * (b - 1);
    assert a - 1 >= 1;
    assert b - 1 >= 1;
    assert (a - 1) * (b - 1) >= 1;
}

method solve(a: int, b: int) returns (result: int)
    requires ValidFarmDimensions(a, b)
    ensures result == RemainingFarmArea(a, b)
    ensures result >= 0

{
    RemainingFarmAreaNonNegative(a, b);
    result := a * b - a - b + 1;
}
