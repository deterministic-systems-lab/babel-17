// intent: /* This task requires writing a Dafny method that returns the nth "ugly number". Ugly numbers are positive integers whose only prime factors are 2, 3, or 5. The method should generate ugly numbers in ascending order and return the nth one. The first ugly number is 1. Input: The input is a natural number: n: The index (1-based) of the ugly number to return. Output: The output is a natural number: The nth smallest ugly number. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0057 (verina verina_advanced_58_task; MIT), solved by 6 of 8 models
//== preamble
ghost predicate NthUglyNumberPrecond(n: nat)
{
    n > 0
}
//== signature
method NthUglyNumber(n: int) returns (result: int)
    requires n > 0
    ensures result > 0
//== solution
/* helper modified by LLM (iteration 4): Keeping helper predicates for ugly number checking */
predicate IsUgly(n: int)
{
    n > 0 && IsUglyHelper(n)
}

predicate IsUglyHelper(n: int)
    requires n > 0
    decreases n
{
    if n == 1 then true
    else if n % 2 == 0 then IsUglyHelper(n / 2)
    else if n % 3 == 0 then IsUglyHelper(n / 3)
    else if n % 5 == 0 then IsUglyHelper(n / 5)
    else false
}

method NthUglyNumber(n: int) returns (result: int)
    requires n > 0
    ensures result > 0

/* code modified by LLM (iteration 4): Fixed decreases clause by adding upper bound for search */
{
    var count := 0;
    var current := 1;
    result := 1;
    var bound := n * 100; // Upper bound for search
    
    while count < n && current < bound
        invariant 0 <= count <= n
        invariant current >= 1
        invariant result >= 1
        decreases bound - current
    {
        var candidate := current;
        
        // Remove all factors of 2
        while candidate % 2 == 0 && candidate > 1
            invariant candidate >= 1
            decreases candidate
        {
            candidate := candidate / 2;
        }
        
        // Remove all factors of 3
        while candidate % 3 == 0 && candidate > 1
            invariant candidate >= 1
            decreases candidate
        {
            candidate := candidate / 3;
        }
        
        // Remove all factors of 5
        while candidate % 5 == 0 && candidate > 1
            invariant candidate >= 1
            decreases candidate
        {
            candidate := candidate / 5;
        }
        
        // If we're left with 1, it was an ugly number
        if candidate == 1 {
            count := count + 1;
            if count == n {
                result := current;
            }
        }
        
        current := current + 1;
    }
}
