// intent: /* This task involves transforming an array of integers by doubling each element. -----Input----- The input consists of: • s: An array of integers. -----Output----- The output is an array of integers where for each valid index i, the element at position i is equal to twice the corresponding element in the input array. -----Note----- The implementation makes use of a recursive helper function to update the array in place. It is assumed that the input array is valid and that the doubling operation does not lead to any overflow issues. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0138 (verina verina_basic_58_task; MIT), solved by 5 of 8 models
//== preamble

//== signature
method DoubleArrayElements(s: seq<int>) returns (result: seq<int>)
    ensures |result| == |s|
    ensures forall i :: 0 <= i < |s| ==> result[i] == 2 * s[i]
//== solution
method DoubleArrayElements(s: seq<int>) returns (result: seq<int>)
    ensures |result| == |s|
    ensures forall i :: 0 <= i < |s| ==> result[i] == 2 * s[i]

{
    result := [];
    var i := 0;
    while i < |s|
        invariant 0 <= i <= |s|
        invariant |result| == i
        invariant forall j :: 0 <= j < i ==> result[j] == 2 * s[j]
    {
        result := result + [2 * s[i]];
        i := i + 1;
    }
}
