// intent: Given two integers X and A (both between 0 and 9 inclusive), output 0 if X is less than A, otherwise output 10.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0522 (apps apps_test_4294; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(x: int, a: int)
{
    0 <= x <= 9 && 0 <= a <= 9
}

ghost predicate CorrectOutput(x: int, a: int, result: int)
{
    result == (if x < a then 0 else 10)
}
//== signature
method Solve(x: int, a: int) returns (result: int)
    requires ValidInput(x, a)
    ensures CorrectOutput(x, a, result)
//== solution
method Solve(x: int, a: int) returns (result: int)
    requires ValidInput(x, a)
    ensures CorrectOutput(x, a, result)

{
    if x < a {
        result := 0;
    } else {
        result := 10;
    }
}
