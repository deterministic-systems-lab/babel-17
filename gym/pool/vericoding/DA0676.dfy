// intent: Given a current rating R and target rating G, find the required performance P such that the new rating equals G, where new rating = (R + P) / 2 = G.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0676 (apps apps_test_4724; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(R: int, G: int) {
    0 <= R <= 4500 && 0 <= G <= 4500
}

ghost function RequiredPerformance(R: int, G: int): int {
    2 * G - R
}

ghost predicate CorrectResult(R: int, G: int, P: int) {
    (R + P) == 2 * G
}
//== signature
method solve(R: int, G: int) returns (result: int)
    requires ValidInput(R, G)
    ensures result == RequiredPerformance(R, G)
    ensures CorrectResult(R, G, result)
//== solution
method solve(R: int, G: int) returns (result: int)
    requires ValidInput(R, G)
    ensures result == RequiredPerformance(R, G)
    ensures CorrectResult(R, G, result)

{
    result := 2 * G - R;
}
