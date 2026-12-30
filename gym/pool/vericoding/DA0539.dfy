// intent: Given A whole apples and P apple pieces, determine the maximum number of apple pies that can be made. Each whole apple can be cut into 3 pieces, and each apple pie requires 2 pieces to make.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0539 (apps apps_test_4327; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(A: int, P: int)
{
    0 <= A <= 100 && 0 <= P <= 100
}

ghost function TotalPieces(A: int, P: int): int
    requires ValidInput(A, P)
{
    A * 3 + P
}

ghost function MaxPies(A: int, P: int): int
    requires ValidInput(A, P)
{
    TotalPieces(A, P) / 2
}
//== signature
method CalculateMaxPies(A: int, P: int) returns (pies: int)
    requires ValidInput(A, P)
    ensures pies == MaxPies(A, P)
    ensures pies >= 0
    ensures pies == (A * 3 + P) / 2
//== solution
method CalculateMaxPies(A: int, P: int) returns (pies: int)
    requires ValidInput(A, P)
    ensures pies == MaxPies(A, P)
    ensures pies >= 0
    ensures pies == (A * 3 + P) / 2

{
    pies := (A * 3 + P) / 2;
}
