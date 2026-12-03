// intent: This task implements a function to increment each element in a list of integers by 1. Given a sequence of integers, the function should return a new sequence where each element is the corresponding element from the input sequence plus one.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0044 (humaneval humaneval_042; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(l: seq<int>)
{
    true
}

ghost predicate CorrectOutput(l: seq<int>, result: seq<int>)
{
    |result| == |l| && 
    forall i :: 0 <= i < |l| ==> result[i] == l[i] + 1
}
//== signature
method incr_list(l: seq<int>) returns (result: seq<int>)
    requires ValidInput(l)
    ensures CorrectOutput(l, result)
//== solution
method incr_list(l: seq<int>) returns (result: seq<int>)
    requires ValidInput(l)
    ensures CorrectOutput(l, result)

{
  result := [];
  var i := 0;
  while i < |l|
    invariant 0 <= i <= |l|
    invariant |result| == i
    invariant forall j :: 0 <= j < i ==> result[j] == l[j] + 1
  {
    result := result + [l[i] + 1];
    i := i + 1;
  }
}
