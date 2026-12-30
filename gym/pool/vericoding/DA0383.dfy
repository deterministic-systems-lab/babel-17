// intent: Given three integers representing counts of red, green, and blue lamps, determine if it's possible to arrange all lamps in a line such that no two adjacent lamps have the same color.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0383 (apps apps_test_2015; MIT), solved by 8 of 9 models
//== preamble
ghost predicate ValidInput(r: int, g: int, b: int)
{
    r >= 1 && g >= 1 && b >= 1
}

ghost function MaxOf3(r: int, g: int, b: int): int
{
    if r >= g && r >= b then r
    else if g >= r && g >= b then g
    else b
}

ghost predicate CanArrange(r: int, g: int, b: int)
    requires ValidInput(r, g, b)
{
    var maxCount := MaxOf3(r, g, b);
    var total := r + g + b;
    2 * maxCount <= total + 1
}
//== signature
method CheckLampArrangement(r: int, g: int, b: int) returns (result: bool)
    requires ValidInput(r, g, b)
    ensures result == CanArrange(r, g, b)
//== solution
method CheckLampArrangement(r: int, g: int, b: int) returns (result: bool)
    requires ValidInput(r, g, b)
    ensures result == CanArrange(r, g, b)

{
    var maxCount := MaxOf3(r, g, b);
    var total := r + g + b;
    result := 2 * maxCount <= total + 1;
}
