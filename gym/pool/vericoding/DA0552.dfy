// intent: Given two integers K and S, count the number of ordered triples (X, Y, Z) where each of X, Y, Z is an integer in the range [0, K] and X + Y + Z = S.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0552 (apps apps_test_4363; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(k: int, s: int) {
    k >= 0 && s >= 0 && s <= 3 * k
}

ghost predicate IsValidTriple(k: int, s: int, x: int, y: int, z: int) {
    0 <= x <= k && 0 <= y <= k && 0 <= z <= k && x + y + z == s
}

ghost function CountValidTriples(k: int, s: int): int
    requires k >= 0
{
    CountValidTriplesHelper(k, s, 0)
}

ghost function CountValidTriplesHelper(k: int, s: int, z: int): int
    requires k >= 0
    requires z >= 0
    decreases if k >= z then k + 1 - z else 0
{
    if z > k then 0
    else CountValidTriplesForZ(k, s, z) + CountValidTriplesHelper(k, s, z + 1)
}

ghost function CountValidTriplesForZ(k: int, s: int, z: int): int
    requires k >= 0
    requires z >= 0
{
    CountValidTriplesForZHelper(k, s, z, 0)
}

ghost function CountValidTriplesForZHelper(k: int, s: int, z: int, y: int): int
    requires k >= 0
    requires z >= 0
    requires y >= 0
    decreases if k >= y then k + 1 - y else 0
{
    if y > k then 0
    else 
        var x := s - y - z;
        var thisCount := if 0 <= x <= k then 1 else 0;
        thisCount + CountValidTriplesForZHelper(k, s, z, y + 1)
}
//== signature
method CountTriples(k: int, s: int) returns (count: int)
    requires ValidInput(k, s)
    ensures count == CountValidTriples(k, s)
    ensures count >= 0
//== solution
lemma CountValidTriplesHelperUnfold(k: int, s: int, z: int)
    requires k >= 0
    requires 0 <= z <= k + 1
    ensures CountValidTriplesHelper(k, s, z) == 
            (if z > k then 0 else CountValidTriplesForZ(k, s, z) + CountValidTriplesHelper(k, s, z + 1))
{
    // This follows directly from the function definition
}

lemma CountValidTriplesForZHelperUnfold(k: int, s: int, z: int, y: int)
    requires k >= 0
    requires z >= 0
    requires 0 <= y <= k + 1
    ensures CountValidTriplesForZHelper(k, s, z, y) ==
            (if y > k then 0
             else (if 0 <= s - y - z <= k then 1 else 0) + CountValidTriplesForZHelper(k, s, z, y + 1))
{
    // This follows directly from the function definition
}

method CountTriples(k: int, s: int) returns (count: int)
    requires ValidInput(k, s)
    ensures count == CountValidTriples(k, s)
    ensures count >= 0

{
    count := 0;
    var z := 0;
    
    while z <= k
        invariant 0 <= z <= k + 1
        invariant count == CountValidTriples(k, s) - CountValidTriplesHelper(k, s, z)
    {
        var y := 0;
        var zCount := 0;
        
        while y <= k
            invariant 0 <= y <= k + 1
            invariant zCount == CountValidTriplesForZ(k, s, z) - CountValidTriplesForZHelper(k, s, z, y)
        {
            var x := s - y - z;
            if 0 <= x && x <= k {
                zCount := zCount + 1;
            }
            y := y + 1;
        }
        
        count := count + zCount;
        z := z + 1;
    }
}
