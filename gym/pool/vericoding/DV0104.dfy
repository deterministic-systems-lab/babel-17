// intent: /* This task requires writing a Dafny method that finds the difference between the first even number and the first odd number in an array of integers. The method should process the array sequentially until it identifies the first even number and the first odd number, and then return the difference calculated as (first even number) minus (first odd number). -----Input----- The input consists of: a: An array of integers. -----Output----- The output is an integer: Returns the difference computed as the first even number minus the first odd number found in the array. -----Note----- The input array is assumed to be non-empty and to contain at least one even number and one odd number. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0104 (verina verina_basic_24_task; MIT), solved by 6 of 8 models
//== preamble
ghost predicate IsEven(n: int)
{
    n % 2 == 0
}

ghost predicate IsOdd(n: int)
{
    n % 2 != 0
}
//== signature
method FirstEvenOddDifference(a: array<int>) returns (result: int)
    requires 
        a.Length > 1 &&
        (exists x :: 0 <= x < a.Length && IsEven(a[x])) &&
        (exists x :: 0 <= x < a.Length && IsOdd(a[x]))
    ensures 
        exists i, j :: 
            0 <= i < a.Length && 0 <= j < a.Length &&
            IsEven(a[i]) && IsOdd(a[j]) &&
            result == a[i] - a[j] &&
            (forall k :: 0 <= k < i ==> IsOdd(a[k])) &&
            (forall k :: 0 <= k < j ==> IsEven(a[k]))
//== solution
method FirstEvenOddDifference(a: array<int>) returns (result: int)
    requires 
        a.Length > 1 &&
        (exists x :: 0 <= x < a.Length && IsEven(a[x])) &&
        (exists x :: 0 <= x < a.Length && IsOdd(a[x]))
    ensures 
        exists i, j :: 
            0 <= i < a.Length && 0 <= j < a.Length &&
            IsEven(a[i]) && IsOdd(a[j]) &&
            result == a[i] - a[j] &&
            (forall k :: 0 <= k < i ==> IsOdd(a[k])) &&
            (forall k :: 0 <= k < j ==> IsEven(a[k]))

{
    var firstEven := -1;
    var firstOdd := -1;
    var i := 0;
    
    while i < a.Length && (firstEven == -1 || firstOdd == -1)
        invariant 0 <= i <= a.Length
        invariant firstEven == -1 || (0 <= firstEven < i && IsEven(a[firstEven]))
        invariant firstOdd == -1 || (0 <= firstOdd < i && IsOdd(a[firstOdd]))
        invariant firstEven == -1 ==> forall k :: 0 <= k < i ==> IsOdd(a[k])
        invariant firstOdd == -1 ==> forall k :: 0 <= k < i ==> IsEven(a[k])
        invariant firstEven != -1 ==> forall k :: 0 <= k < firstEven ==> IsOdd(a[k])
        invariant firstOdd != -1 ==> forall k :: 0 <= k < firstOdd ==> IsEven(a[k])
    {
        if firstEven == -1 && IsEven(a[i]) {
            firstEven := i;
        }
        if firstOdd == -1 && IsOdd(a[i]) {
            firstOdd := i;
        }
        i := i + 1;
    }
    
    result := a[firstEven] - a[firstOdd];
}
