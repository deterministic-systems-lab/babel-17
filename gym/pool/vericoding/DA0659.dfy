// intent: Calculate how many hours remain from M o'clock (24-hour format) on December 30th until New Year (0 o'clock on January 1st). M is an integer between 1 and 23 inclusive.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0659 (apps apps_test_4692; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(M: int)
{
    1 <= M <= 23
}

ghost function HoursUntilNewYear(M: int): int
    requires ValidInput(M)
{
    48 - M
}

ghost predicate ValidOutput(M: int, result: int)
    requires ValidInput(M)
{
    result == HoursUntilNewYear(M) && 25 <= result <= 47
}
//== signature
method solve(M: int) returns (result: int)
    requires ValidInput(M)
    ensures ValidOutput(M, result)
//== solution
lemma HoursUntilNewYearBounds(M: int)
    requires ValidInput(M)
    ensures 25 <= HoursUntilNewYear(M) <= 47
{
    // M is between 1 and 23
    // So 48 - M is between 48 - 23 = 25 and 48 - 1 = 47
}

method solve(M: int) returns (result: int)
    requires ValidInput(M)
    ensures ValidOutput(M, result)

{
    result := 48 - M;
    HoursUntilNewYearBounds(M);
}
