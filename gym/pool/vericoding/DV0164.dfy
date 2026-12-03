// intent: /* You are given an array of integers and a threshold value k. The problem is to create a new array where every element greater than k is replaced with -1 while every other element remains unchanged. -----Input----- The input consists of: • arr: An array of integers. • k: An integer used as the threshold for replacement. -----Output----- The output is an array of integers that satisfies the following conditions: • For every index i, if arr[i] is greater than k, then the returned array at index i is -1. • For every index i, if arr[i] is less than or equal to k, then the returned array at index i remains unchanged. -----Note----- It is assumed that the input array may be empty or non-empty, and that k can be any integer. There are no additional preconditions. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0164 (verina verina_basic_84_task; MIT), solved by 4 of 8 models
//== preamble
/* Helper function to process the replacement loop */
ghost function ReplaceLoopSpec(oldArr: seq<int>, k: int, i: nat, acc: seq<int>): seq<int>
//== signature
method Replace(arr: seq<int>, k: int) returns (result: seq<int>)
    ensures
        |result| == |arr| &&
        (forall i :: 0 <= i < |arr| ==> (arr[i] > k ==> result[i] == -1)) &&
        (forall i :: 0 <= i < |arr| ==> (arr[i] <= k ==> result[i] == arr[i]))
//== solution
method Replace(arr: seq<int>, k: int) returns (result: seq<int>)
    ensures
        |result| == |arr| &&
        (forall i :: 0 <= i < |arr| ==> (arr[i] > k ==> result[i] == -1)) &&
        (forall i :: 0 <= i < |arr| ==> (arr[i] <= k ==> result[i] == arr[i]))

{
  /* code modified by LLM (iteration 2): implementing loop-based replacement */
  var i := 0;
  result := [];
  while i < |arr|
    invariant 0 <= i <= |arr|
    invariant |result| == i
    invariant forall j :: 0 <= j < i ==> (arr[j] > k ==> result[j] == -1)
    invariant forall j :: 0 <= j < i ==> (arr[j] <= k ==> result[j] == arr[j])
  {
    if arr[i] > k {
      result := result + [-1];
    } else {
      result := result + [arr[i]];
    }
    i := i + 1;
  }
}
