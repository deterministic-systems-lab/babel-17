// intent: Two friends at integer positions a and b on a number line need to meet at the same position. Each move costs increasing tiredness: 1st move costs 1, 2nd move costs 2, etc. Find the minimum total tiredness for both friends to meet.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0113 (apps apps_test_600; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(a: int, b: int)
{
    a >= 1 && a <= 1000 && b >= 1 && b <= 1000 && a != b
}

ghost function OptimalMeetingPoint(a: int, b: int): int
{
    (a + b) / 2
}

ghost function MinimumTotalTiredness(a: int, b: int): int
    requires ValidInput(a, b)
{
    var c := OptimalMeetingPoint(a, b);
    tirednessForSteps(abs(c - a)) + tirednessForSteps(abs(b - c))
}
//== signature
method solve(a: int, b: int) returns (result: int)
    requires ValidInput(a, b)
    ensures result >= 0
    ensures result == MinimumTotalTiredness(a, b)
//== solution
function abs(x: int): int
{
    if x >= 0 then x else -x
}

function tirednessForSteps(n: int): int
    requires n >= 0
{
    n * (n + 1) / 2
}

lemma TirednessNonNegative(n: int)
    requires n >= 0
    ensures tirednessForSteps(n) >= 0
{
    // Dafny can prove this automatically
}

lemma OptimalMeetingPointProperties(a: int, b: int)
    requires ValidInput(a, b)
    ensures a <= b ==> a <= OptimalMeetingPoint(a, b) <= b
    ensures b <= a ==> b <= OptimalMeetingPoint(a, b) <= a
{
    // Dafny can prove this automatically
}

method solve(a: int, b: int) returns (result: int)
    requires ValidInput(a, b)
    ensures result >= 0
    ensures result == MinimumTotalTiredness(a, b)

{
    var c := OptimalMeetingPoint(a, b);
    var dist_a := abs(c - a);
    var dist_b := abs(b - c);
    
    TirednessNonNegative(dist_a);
    TirednessNonNegative(dist_b);
    
    var tiredness_a := tirednessForSteps(dist_a);
    var tiredness_b := tirednessForSteps(dist_b);
    
    result := tiredness_a + tiredness_b;
}
