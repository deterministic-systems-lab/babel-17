// intent: Given n notes where each note i has maximum playable volume a_i and required total volume b_i, find piano volume x_i and guitar volume y_i such that 1 ≤ x_i ≤ a_i, 1 ≤ y_i ≤ a_i, and x_i + y_i = b_i. For playable notes, add x_i × y_i to total joy. For unplayable notes, subtract 1. Return the maximum possible total joy.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0407 (apps apps_test_2241; MIT), solved by 7 of 9 models
//== preamble
ghost function sum_contributions(a: seq<int>, b: seq<int>): int
    requires |a| == |b|
{
    if |a| == 0 then 0
    else 
        (if b[0] > 1 && 2 * a[0] >= b[0] then
            var x := b[0] / 2;
            var y := b[0] - x;
            x * y
         else -1) + sum_contributions(a[1..], b[1..])
}
//== signature
method solve(a: seq<int>, b: seq<int>) returns (result: int)
    requires |a| == |b|
    ensures result == sum_contributions(a, b)
//== solution
lemma sum_contributions_append(a: seq<int>, b: seq<int>, i: int)
    requires |a| == |b|
    requires 0 <= i <= |a|
    ensures sum_contributions(a[i..], b[i..]) == 
            if i == |a| then 0
            else (if b[i] > 1 && 2 * a[i] >= b[i] then
                    var x := b[i] / 2;
                    var y := b[i] - x;
                    x * y
                  else -1) + sum_contributions(a[i+1..], b[i+1..])
{
    if i == |a| {
        assert a[i..] == [];
        assert b[i..] == [];
    } else {
        assert a[i..][0] == a[i];
        assert b[i..][0] == b[i];
        assert a[i..][1..] == a[i+1..];
        assert b[i..][1..] == b[i+1..];
    }
}

method solve(a: seq<int>, b: seq<int>) returns (result: int)
    requires |a| == |b|
    ensures result == sum_contributions(a, b)

{
    result := 0;
    var i := |a|;
    
    while i > 0
        invariant 0 <= i <= |a|
        invariant result == sum_contributions(a[i..], b[i..])
    {
        i := i - 1;
        
        var contribution: int;
        if b[i] > 1 && 2 * a[i] >= b[i] {
            var x := b[i] / 2;
            var y := b[i] - x;
            contribution := x * y;
        } else {
            contribution := -1;
        }
        
        sum_contributions_append(a, b, i);
        result := contribution + result;
    }
}
