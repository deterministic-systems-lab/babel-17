// intent: Given N attendees at a brain dinner (including Heidi), determine the minimum number of brains needed in a chest for Heidi to survive. Heidi makes the first proposal for brain distribution, which must be accepted by at least half of all attendees (including herself) for her to survive.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0173 (apps apps_test_858; MIT), solved by 8 of 9 models
//== preamble
ghost predicate IsPowerOfTwo(n: int) 
    decreases n
{
    if n <= 0 then false
    else if n == 1 then true
    else if n % 2 == 1 then false
    else IsPowerOfTwo(n / 2)
}

ghost predicate ValidInput(n: int) {
    n >= 1
}

ghost predicate CorrectResult(n: int, result: int) {
    if n % 2 == 1 then 
        result == (n - 1) / 2
    else 
        exists z :: 1 <= z <= n && IsPowerOfTwo(z) && z <= n && z * 2 > n && result == (n - z) / 2
}
//== signature
method solve(n: int) returns (result: int)
    requires ValidInput(n)
    ensures CorrectResult(n, result)
//== solution
lemma PowerOfTwoExists(n: int)
    requires n >= 2 && n % 2 == 0
    ensures exists z :: 1 <= z <= n && IsPowerOfTwo(z) && z <= n && z * 2 > n
{
    var z := 1;
    while z * 2 <= n
        invariant 1 <= z <= n
        invariant IsPowerOfTwo(z)
        invariant z <= n
    {
        z := z * 2;
        assert IsPowerOfTwo(z);
    }
    assert z * 2 > n;
    assert 1 <= z <= n && IsPowerOfTwo(z) && z <= n && z * 2 > n;
}

lemma PowerOfTwoDoubling(z: int)
    requires z >= 1
    requires IsPowerOfTwo(z)
    ensures IsPowerOfTwo(2 * z)
{
    // This follows from the definition of IsPowerOfTwo
    assert (2 * z) % 2 == 0;
    assert (2 * z) / 2 == z;
}

method solve(n: int) returns (result: int)
    requires ValidInput(n)
    ensures CorrectResult(n, result)

{
    if n % 2 == 1 {
        result := (n - 1) / 2;
    } else {
        var z := 1;
        while z * 2 <= n
            invariant 1 <= z <= n
            invariant IsPowerOfTwo(z)
            invariant z <= n
        {
            PowerOfTwoDoubling(z);
            z := z * 2;
        }
        result := (n - z) / 2;
    }
}
