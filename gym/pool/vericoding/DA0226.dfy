// intent: Given n candies and k people (numbered 1 to k), find the maximum number of candies person 1 can receive. Person 1 chooses an integer x and distributes candies cyclically: first x candies to person 1, next x to person 2, ..., next x to person k, then repeat the cycle. Remaining candies are discarded. Constraints: 1 ≤ x ≤ M, no person can receive candies more than D times.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0226 (apps apps_test_1065; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int, k: int, M: int, D: int) {
    2 <= n && 2 <= k <= n && 1 <= M <= n && 1 <= D <= n && M * D * k >= n
}

ghost function CandiesUsed(x: int, d: int, k: int): int {
    x * ((d - 1) * k + 1)
}

ghost predicate ValidDistribution(x: int, d: int, n: int, k: int, M: int, D: int) {
    1 <= x <= M && 1 <= d <= D && CandiesUsed(x, d, k) <= n
}

ghost function Person1Candies(x: int, d: int): int {
    x * d
}
//== signature
method solve(n: int, k: int, M: int, D: int) returns (result: int)
    requires ValidInput(n, k, M, D)
    ensures result >= 0
    ensures result <= M * D
    ensures forall x: int, d: int :: ValidDistribution(x, d, n, k, M, D) ==> Person1Candies(x, d) <= result
    ensures exists x: int, d: int :: ValidDistribution(x, d, n, k, M, D) && Person1Candies(x, d) == result
//== solution
lemma MaxExists(n: int, k: int, M: int, D: int)
    requires ValidInput(n, k, M, D)
    ensures exists x: int, d: int :: ValidDistribution(x, d, n, k, M, D)
{
    // Since M * D * k >= n, we know that x = 1, d = 1 is always valid
    assert CandiesUsed(1, 1, k) == 1 * ((1 - 1) * k + 1) == 1;
    assert 1 <= n;
    assert ValidDistribution(1, 1, n, k, M, D);
}

lemma CandiesUsedFormula(x: int, d: int, k: int)
    ensures CandiesUsed(x, d, k) == x * (d * k - k + 1)
{
    calc == {
        CandiesUsed(x, d, k);
        x * ((d - 1) * k + 1);
        x * (d * k - k + 1);
    }
}

lemma ValidDistributionBounds(x: int, d: int, n: int, k: int, M: int, D: int)
    requires ValidInput(n, k, M, D)
    requires ValidDistribution(x, d, n, k, M, D)
    ensures Person1Candies(x, d) <= M * D
{
    assert x <= M && d <= D;
    assert Person1Candies(x, d) == x * d;
    assert x * d <= M * D;
}

lemma PreserveMaxInvariant(maxCandies: int, x: int, d: int, n: int, k: int, M: int, D: int)
    requires ValidInput(n, k, M, D)
    requires 1 <= x <= M
    requires 1 <= d <= D
    requires exists xi: int, di: int :: ValidDistribution(xi, di, n, k, M, D) && Person1Candies(xi, di) == maxCandies
    ensures exists xi: int, di: int :: ValidDistribution(xi, di, n, k, M, D) && Person1Candies(xi, di) == maxCandies
{
    // This lemma just confirms the existential is preserved
}

method solve(n: int, k: int, M: int, D: int) returns (result: int)
    requires ValidInput(n, k, M, D)
    ensures result >= 0
    ensures result <= M * D
    ensures forall x: int, d: int :: ValidDistribution(x, d, n, k, M, D) ==> Person1Candies(x, d) <= result
    ensures exists x: int, d: int :: ValidDistribution(x, d, n, k, M, D) && Person1Candies(x, d) == result

{
    MaxExists(n, k, M, D);
    
    var maxCandies := 1;  // Person1Candies(1, 1) = 1
    var bestX := 1;
    var bestD := 1;
    
    var x := 1;
    while x <= M
        invariant 1 <= x <= M + 1
        invariant 1 <= bestX <= M && 1 <= bestD <= D
        invariant ValidDistribution(bestX, bestD, n, k, M, D)
        invariant maxCandies == Person1Candies(bestX, bestD)
        invariant forall xi: int, di: int :: 1 <= xi < x && 1 <= di <= D && ValidDistribution(xi, di, n, k, M, D) ==> Person1Candies(xi, di) <= maxCandies
        decreases M + 1 - x
    {
        var d := 1;
        while d <= D
            invariant 1 <= d <= D + 1
            invariant 1 <= bestX <= M && 1 <= bestD <= D
            invariant ValidDistribution(bestX, bestD, n, k, M, D)
            invariant maxCandies == Person1Candies(bestX, bestD)
            invariant forall xi: int, di: int :: ((1 <= xi < x && 1 <= di <= D) || (xi == x && 1 <= di < d)) && ValidDistribution(xi, di, n, k, M, D) ==> Person1Candies(xi, di) <= maxCandies
            decreases D + 1 - d
        {
            if CandiesUsed(x, d, k) <= n {
                var candies := x * d;
                if candies > maxCandies {
                    maxCandies := candies;
                    bestX := x;
                    bestD := d;
                }
            }
            d := d + 1;
        }
        x := x + 1;
    }
    
    assert ValidDistribution(bestX, bestD, n, k, M, D) && Person1Candies(bestX, bestD) == maxCandies;
    ValidDistributionBounds(bestX, bestD, n, k, M, D);
    
    result := maxCandies;
}
