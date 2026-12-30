// intent: Given three bell prices a, b, and c (in yen), find the minimum cost to purchase exactly two bells of different types. Constraints: 1 ≤ a, b, c ≤ 10000 (integers)
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0668 (apps apps_test_4711; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(a: int, b: int, c: int) {
    1 <= a <= 10000 && 1 <= b <= 10000 && 1 <= c <= 10000
}

ghost function MinOfThree(x: int, y: int, z: int): int {
    if x <= y && x <= z then x
    else if y <= z then y
    else z
}

ghost function CorrectResult(a: int, b: int, c: int): int {
    MinOfThree(a + b, a + c, b + c)
}
//== signature
method solve(a: int, b: int, c: int) returns (result: int)
    requires ValidInput(a, b, c)
    ensures result == CorrectResult(a, b, c)
//== solution
method solve(a: int, b: int, c: int) returns (result: int)
    requires ValidInput(a, b, c)
    ensures result == CorrectResult(a, b, c)

{
    var sum1 := a + b;
    var sum2 := a + c;
    var sum3 := b + c;
    
    if sum1 <= sum2 && sum1 <= sum3 {
        result := sum1;
    } else if sum2 <= sum3 {
        result := sum2;
    } else {
        result := sum3;
    }
}
