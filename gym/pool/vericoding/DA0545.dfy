// intent: Transform an array of integers where odd numbers remain unchanged and even numbers are decremented by 1.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0545 (apps apps_test_4340; MIT), solved by 8 of 9 models
//== preamble
ghost function TransformElement(x: int): int
{
    if x % 2 == 0 then x - 1 else x
}

ghost predicate ValidTransformation(input: seq<int>, output: seq<int>)
{
    |output| == |input| &&
    forall i :: 0 <= i < |input| ==> output[i] == TransformElement(input[i])
}
//== signature
method solve(a: seq<int>) returns (result: seq<int>)
    ensures ValidTransformation(a, result)
//== solution
lemma TransformElementCorrect(x: int)
    ensures TransformElement(x) == if x % 2 == 0 then x - 1 else x
{
}

method solve(a: seq<int>) returns (result: seq<int>)
    ensures ValidTransformation(a, result)

{
    result := [];
    var i := 0;
    while i < |a|
        invariant 0 <= i <= |a|
        invariant |result| == i
        invariant forall j :: 0 <= j < i ==> result[j] == TransformElement(a[j])
    {
        result := result + [TransformElement(a[i])];
        i := i + 1;
    }
}
