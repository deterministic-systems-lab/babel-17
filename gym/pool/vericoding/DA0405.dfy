// intent: Given n emotes with happiness values, use emotes m times total to maximize happiness. Cannot use the same emote more than k consecutive times. // Assumes optimal strategy using highest and second highest values
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0405 (apps apps_test_2220; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int, m: int, k: int, emotes: seq<int>)
{
    n >= 2 && k >= 1 && m >= 1 && |emotes| == n &&
    forall i :: 0 <= i < |emotes| ==> emotes[i] >= 1
}

ghost function MaxHappiness(n: int, m: int, k: int, emotes: seq<int>): int
    requires ValidInput(n, m, k, emotes)
{
    var k_plus_1 := k + 1;
    var total := m / k_plus_1;
    var remainder := m % k_plus_1;

    var max_val := MaxValue(emotes);
    var second_max_val := SecondMaxValue(emotes);
    remainder * max_val + max_val * (total * k) + second_max_val * total
}

ghost function MaxValue(s: seq<int>): int
    requires |s| >= 1
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
    ensures MaxValue(s) >= 1
    ensures exists i :: 0 <= i < |s| && s[i] == MaxValue(s)
{
    if |s| == 1 then s[0]
    else if s[0] >= MaxValue(s[1..]) then s[0]
    else MaxValue(s[1..])
}

ghost function SecondMaxValue(s: seq<int>): int
    requires |s| >= 2
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
{
    var max_val := MaxValue(s);
    var filtered := FilterOut(s, max_val, 1);
    if |filtered| > 0 then MaxValue(filtered) else 1
}

ghost function FilterOut(s: seq<int>, val: int, count: int): seq<int>
    requires count >= 0
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
    ensures forall i :: 0 <= i < |FilterOut(s, val, count)| ==> FilterOut(s, val, count)[i] >= 1
{
    if |s| == 0 || count == 0 then s
    else if s[0] == val then FilterOut(s[1..], val, count - 1)
    else [s[0]] + FilterOut(s[1..], val, count)
}
//== signature
method solve(n: int, m: int, k: int, emotes: seq<int>) returns (result: int)
    requires ValidInput(n, m, k, emotes)
    ensures result >= 0
//== solution
lemma MaxValueProperties(s: seq<int>)
    requires |s| >= 1
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
    ensures MaxValue(s) >= 1
    ensures exists i :: 0 <= i < |s| && s[i] == MaxValue(s)
{
    // Already ensured by MaxValue postconditions
}

lemma SecondMaxValueBounds(s: seq<int>)
    requires |s| >= 2
    requires forall i :: 0 <= i < |s| ==> s[i] >= 1
    ensures SecondMaxValue(s) >= 1
{
    var max_val := MaxValue(s);
    var filtered := FilterOut(s, max_val, 1);
    if |filtered| > 0 {
        MaxValueProperties(filtered);
    }
}

method solve(n: int, m: int, k: int, emotes: seq<int>) returns (result: int)
    requires ValidInput(n, m, k, emotes)
    ensures result >= 0

{
    var k_plus_1 := k + 1;
    var total := m / k_plus_1;
    var remainder := m % k_plus_1;
    
    var max_val := MaxValue(emotes);
    var second_max_val := SecondMaxValue(emotes);
    
    MaxValueProperties(emotes);
    SecondMaxValueBounds(emotes);
    
    var happiness := remainder * max_val + max_val * (total * k) + second_max_val * total;
    
    assert max_val >= 1;
    assert second_max_val >= 1;
    assert remainder >= 0;
    assert total >= 0;
    assert happiness >= 0;
    
    result := happiness;
}
