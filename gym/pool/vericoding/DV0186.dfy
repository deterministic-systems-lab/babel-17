// intent: /* The task is to compute the element-wise sum of two integer arrays. The result should be a new array where each element is the sum of the corresponding elements from the two input arrays. The problem assumes that both arrays have the same length. Input: The input consists of two parameters: • a: An array of integers. • b: An array of integers. Note: Both arrays must have the same length. Output: The output is an array of integers that: • Has the same size as the input arrays. • Contains elements where each element at index i is computed as a[i] + b[i] from the input arrays. Note: It is assumed that the two input arrays have equal lengths. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0186 (verina verina_basic_106_task; MIT), solved by 7 of 8 models
//== preamble

//== signature
method ArraySum(a: seq<int>, b: seq<int>) returns (result: seq<int>)
    requires |a| == |b|
    ensures |result| == |a|
    ensures forall i :: 0 <= i < |a| ==> result[i] == a[i] + b[i]
//== solution
method ArraySum(a: seq<int>, b: seq<int>) returns (result: seq<int>)
    requires |a| == |b|
    ensures |result| == |a|
    ensures forall i :: 0 <= i < |a| ==> result[i] == a[i] + b[i]

{
  result := seq(|a|, i requires 0 <= i < |a| => a[i] + b[i]);
}
