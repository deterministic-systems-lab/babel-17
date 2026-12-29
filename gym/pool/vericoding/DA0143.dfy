// intent: Given n hotels at distinct integer coordinates on a number line, find the number of positions where a new hotel can be built such that the minimum distance from the new hotel to any existing hotel is exactly d.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0143 (apps apps_test_726; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(n: int, d: int, hotels: seq<int>)
{
    n > 0 && d > 0 && |hotels| == n &&
    (forall i :: 0 <= i < n - 1 ==> hotels[i] < hotels[i + 1])
}

ghost function SumContributions(hotels: seq<int>, d: int, i: int): int
    requires 0 <= i <= |hotels| - 1
    requires d > 0
    requires forall j :: 0 <= j < |hotels| - 1 ==> hotels[j] < hotels[j + 1]
{
    if i == 0 then 0
    else
        var gap := hotels[i] - hotels[i-1];
        var contribution := if gap == 2*d then 1 else if gap > 2*d then 2 else 0;
        contribution + SumContributions(hotels, d, i-1)
}

ghost predicate CorrectResult(n: int, d: int, hotels: seq<int>, result: int)
    requires ValidInput(n, d, hotels)
{
    result == 2 + SumContributions(hotels, d, n-1) && result >= 2
}
//== signature
method solve(n: int, d: int, hotels: seq<int>) returns (result: int)
    requires ValidInput(n, d, hotels)
    ensures CorrectResult(n, d, hotels, result)
//== solution
lemma SumContributionsIterative(hotels: seq<int>, d: int, k: int)
    requires d > 0
    requires 0 <= k <= |hotels| - 1
    requires forall j :: 0 <= j < |hotels| - 1 ==> hotels[j] < hotels[j + 1]
    ensures SumContributions(hotels, d, k) == ComputeSumIteratively(hotels, d, k)
{
    if k == 0 {
        assert SumContributions(hotels, d, 0) == 0;
        assert ComputeSumIteratively(hotels, d, 0) == 0;
    } else {
        SumContributionsIterative(hotels, d, k - 1);
        assert SumContributions(hotels, d, k) == ComputeSumIteratively(hotels, d, k);
    }
}

function ComputeSumIteratively(hotels: seq<int>, d: int, k: int): int
    requires d > 0
    requires 0 <= k <= |hotels| - 1
    requires forall j :: 0 <= j < |hotels| - 1 ==> hotels[j] < hotels[j + 1]
{
    if k == 0 then 0
    else 
        var gap := hotels[k] - hotels[k-1];
        var contribution := if gap == 2*d then 1 else if gap > 2*d then 2 else 0;
        ComputeSumIteratively(hotels, d, k - 1) + contribution
}

method solve(n: int, d: int, hotels: seq<int>) returns (result: int)
    requires ValidInput(n, d, hotels)
    ensures CorrectResult(n, d, hotels, result)

{
    result := 2;
    var i := 1;
    
    while i < n
        invariant 1 <= i <= n
        invariant result == 2 + SumContributions(hotels, d, i - 1)
    {
        var gap := hotels[i] - hotels[i-1];
        var contribution := if gap == 2*d then 1 else if gap > 2*d then 2 else 0;
        result := result + contribution;
        i := i + 1;
    }
}
