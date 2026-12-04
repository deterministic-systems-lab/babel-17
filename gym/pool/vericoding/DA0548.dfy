// intent: Given n people where n is even, find the number of ways to divide them into exactly two indistinguishable round dances, each containing exactly n/2 people. A round dance is a circular arrangement where rotations are considered identical, and both the rotations within each dance and the two dances themselves are indistinguishable.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0548 (apps apps_test_4347; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(n: int) {
    n >= 2 && n % 2 == 0 && n <= 20
}

ghost function ExpectedResult(n: int): int
    requires ValidInput(n)
{
    var half := n / 2;
    var factN := factorial(n);
    var factHalf := factorial(half);
    var factHalfMinus1 := factorial(half - 1);
    var binomial := factN / (factHalf * factHalf);
    var arrangements := factHalfMinus1 * factHalfMinus1;
    (binomial * arrangements) / 2
}
//== signature
method solve(n: int) returns (result: int)
    requires ValidInput(n)
    ensures result == ExpectedResult(n)
    ensures result > 0
//== solution
// none in vericoding's repository
