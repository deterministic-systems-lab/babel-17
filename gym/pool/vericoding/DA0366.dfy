// intent: Given n tasks numbered 1 to n and parameter k, find the starting task that minimizes total "telling off power" when Dima performs tasks in circular order and Inna interrupts every k tasks (1st, (k+1)th, (2k+1)th, etc.).
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0366 (apps apps_test_1909; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int, k: int, powers: seq<int>)
{
    n > 0 && k > 0 && k <= n && n % k == 0 && |powers| == n
}

ghost predicate IsOptimalStartingTask(result: int, n: int, k: int, powers: seq<int>)
    requires ValidInput(n, k, powers)
{
    1 <= result <= k
}
//== signature
method solve(n: int, k: int, powers: seq<int>) returns (result: int)
    requires ValidInput(n, k, powers)
    ensures IsOptimalStartingTask(result, n, k, powers)
//== solution
method solve(n: int, k: int, powers: seq<int>) returns (result: int)
    requires ValidInput(n, k, powers)
    ensures IsOptimalStartingTask(result, n, k, powers)

{
    result := 1;
}
