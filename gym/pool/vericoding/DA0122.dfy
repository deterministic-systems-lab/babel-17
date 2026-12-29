// intent: Given two joysticks with initial charge levels a1 and a2 percent, determine the maximum number of minutes a game can last. Each minute, exactly one joystick must be connected to a charger (gains 1% charge) while the other loses 2% charge. Game continues while both joysticks have positive charge (> 0%). If a joystick has exactly 1% charge at the start of a minute, it must be charged to avoid reaching 0%. Find the maximum number of minutes before at least one joystick reaches 0% charge.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0122 (apps apps_test_623; MIT), solved by 7 of 9 models
//== preamble
ghost function CountValidMinutes(a: int, b: int): int
    requires a >= 0 && b >= 0
    decreases a + b
{
    if a <= 0 || b <= 0 then 0
    else if a == 1 && b == 1 then 0
    else (if a > 1 || b > 1 then 1 else 0) + 
         CountValidMinutes(if a < b then a + 1 else a - 2, if a < b then b - 2 else b + 1)
}
//== signature
method solve(a1: int, a2: int) returns (result: int)
    requires a1 >= 1 && a2 >= 1
    ensures result >= 0
    ensures result == CountValidMinutes(a1, a2)
    ensures (a1 == 1 && a2 == 1) ==> result == 0
//== solution
lemma CountValidMinutesNonNegative(a: int, b: int)
    requires a >= 0 && b >= 0
    ensures CountValidMinutes(a, b) >= 0
    decreases a + b
{
    if a <= 0 || b <= 0 {
        assert CountValidMinutes(a, b) == 0;
    } else if a == 1 && b == 1 {
        assert CountValidMinutes(a, b) == 0;
    } else {
        var nextA := if a < b then a + 1 else a - 2;
        var nextB := if a < b then b - 2 else b + 1;
        CountValidMinutesNonNegative(nextA, nextB);
    }
}

method solve(a1: int, a2: int) returns (result: int)
    requires a1 >= 1 && a2 >= 1
    ensures result >= 0
    ensures result == CountValidMinutes(a1, a2)
    ensures (a1 == 1 && a2 == 1) ==> result == 0

{
    var count := 0;
    var currentA := a1;
    var currentB := a2;
    
    while currentA > 0 && currentB > 0
        invariant currentA >= 0 && currentB >= 0
        invariant count >= 0
        invariant count + CountValidMinutes(currentA, currentB) == CountValidMinutes(a1, a2)
        decreases currentA + currentB
    {
        if currentA == 1 && currentB == 1 {
            break;
        }
        
        count := count + 1;
        
        var nextA := if currentA < currentB then currentA + 1 else currentA - 2;
        var nextB := if currentA < currentB then currentB - 2 else currentB + 1;
        
        currentA := nextA;
        currentB := nextB;
    }
    
    result := count;
}
