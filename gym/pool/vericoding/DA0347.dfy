// intent: Given two integers A and B where A = X + Y and B = X - Y, find the original integers X and Y. The inputs are constrained to be between -100 and 100, and unique integer solutions are guaranteed to exist.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0347 (apps apps_test_1788; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(a: int, b: int)
{
    -100 <= a <= 100 && -100 <= b <= 100 && (a + b) % 2 == 0 && (a - b) % 2 == 0
}

ghost predicate CorrectSolution(a: int, b: int, x: int, y: int)
{
    a == x + y && b == x - y
}
//== signature
method solve(a: int, b: int) returns (x: int, y: int)
    requires ValidInput(a, b)
    ensures CorrectSolution(a, b, x, y)
//== solution
method solve(a: int, b: int) returns (x: int, y: int)
    requires ValidInput(a, b)
    ensures CorrectSolution(a, b, x, y)

{
    x := (a + b) / 2;
    y := (a - b) / 2;
}
