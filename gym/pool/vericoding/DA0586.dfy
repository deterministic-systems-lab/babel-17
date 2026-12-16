// intent: Given a seat of width X centimeters, determine the maximum number of people that can sit on it. Each person occupies Y centimeters, and there must be at least Z centimeters of gap between any two people and between each end of the seat and the nearest person.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0586 (apps apps_test_4466; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(x: int, y: int, z: int)
{
    x >= 1 && y >= 1 && z >= 1 && y + 2 * z <= x
}

ghost function MaxPeople(x: int, y: int, z: int): int
    requires ValidInput(x, y, z)
{
    (x - z) / (y + z)
}

ghost predicate ValidSolution(x: int, y: int, z: int, result: int)
    requires ValidInput(x, y, z)
{
    result == MaxPeople(x, y, z) &&
    result >= 0 &&
    result * (y + z) <= x - z < (result + 1) * (y + z)
}
//== signature
method solve(x: int, y: int, z: int) returns (result: int)
    requires ValidInput(x, y, z)
    ensures ValidSolution(x, y, z, result)
//== solution
lemma DivisionProperty(dividend: int, divisor: int, quotient: int)
    requires divisor > 0
    requires quotient == dividend / divisor
    ensures quotient * divisor <= dividend < (quotient + 1) * divisor
{
    // This lemma captures the fundamental property of integer division
    // Dafny can prove this automatically
}

lemma MaxPeopleNonNegative(x: int, y: int, z: int)
    requires ValidInput(x, y, z)
    ensures MaxPeople(x, y, z) >= 0
{
    assert y + z >= 2; // Since y >= 1 and z >= 1
    assert x >= y + 2 * z; // From ValidInput
    assert x - z >= y + z; // Rearranging the above
    assert x - z >= 2; // Since y + z >= 2
    assert (x - z) / (y + z) >= 0; // Division of non-negative by positive
}

method solve(x: int, y: int, z: int) returns (result: int)
    requires ValidInput(x, y, z)
    ensures ValidSolution(x, y, z, result)

{
    result := (x - z) / (y + z);
    
    // Verify that result satisfies all conditions
    MaxPeopleNonNegative(x, y, z);
    assert result >= 0;
    
    DivisionProperty(x - z, y + z, result);
    assert result * (y + z) <= x - z < (result + 1) * (y + z);
}
