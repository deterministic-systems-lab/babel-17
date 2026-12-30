// intent: Given a circular building with n entrances numbered 1 to n, determine the final entrance number after walking from entrance a by b entrances. Positive b means walking forward (increasing order), negative b means walking backward (decreasing order), and b=0 means staying at the starting entrance.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0078 (apps apps_test_433; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(n: int, a: int, b: int) {
    n >= 1 && 1 <= a <= n && -100 <= b <= 100
}

ghost function FinalEntrance(n: int, a: int, b: int): int
    requires ValidInput(n, a, b)
{
    ((a - 1 + b) % n + n) % n + 1
}

ghost predicate ValidOutput(result: int, n: int) {
    1 <= result <= n
}
//== signature
method solve(n: int, a: int, b: int) returns (result: int)
    requires ValidInput(n, a, b)
    ensures ValidOutput(result, n)
    ensures result == FinalEntrance(n, a, b)
//== solution
lemma FinalEntranceCorrectness(n: int, a: int, b: int)
    requires ValidInput(n, a, b)
    ensures 1 <= FinalEntrance(n, a, b) <= n
{
    var temp := (a - 1 + b) % n;
    var normalized := (temp + n) % n;
    assert 0 <= normalized < n;
    assert 1 <= normalized + 1 <= n;
}

method solve(n: int, a: int, b: int) returns (result: int)
    requires ValidInput(n, a, b)
    ensures ValidOutput(result, n)
    ensures result == FinalEntrance(n, a, b)

{
    FinalEntranceCorrectness(n, a, b);
    var temp := (a - 1 + b) % n;
    result := (temp + n) % n + 1;
}
