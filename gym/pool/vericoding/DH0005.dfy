// intent: This verification task involves implementing a method that inserts a delimiter between every two consecutive elements in a sequence of integers. The method should handle edge cases like empty sequences or single-element sequences, and for longer sequences, it should produce a result with alternating original elements and delimiters.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0005 (humaneval humaneval_005; MIT), solved by 6 of 9 models
//== preamble
ghost predicate ValidInput(numbers: seq<int>, delimiter: int)
{
    true // Any sequence and delimiter are valid inputs
}

ghost predicate ValidOutput(numbers: seq<int>, delimiter: int, result: seq<int>)
{
    if |numbers| <= 1 then
        result == numbers
    else
        |result| == 2 * |numbers| - 1 &&
        (forall i :: 0 <= i < |numbers| ==> result[2 * i] == numbers[i]) &&
        (forall i :: 0 <= i < |numbers| - 1 ==> result[2 * i + 1] == delimiter)
}
//== signature
method InsertDelimiter(numbers: seq<int>, delimiter: int) returns (result: seq<int>)
    requires ValidInput(numbers, delimiter)
    ensures ValidOutput(numbers, delimiter, result)
//== solution
method InsertDelimiter(numbers: seq<int>, delimiter: int) returns (result: seq<int>)
    requires ValidInput(numbers, delimiter)
    ensures ValidOutput(numbers, delimiter, result)

{
  /* code modified by LLM (iteration 2): Fixed loop invariants and bounds */
  if |numbers| <= 1 {
    result := numbers;
  } else {
    result := [];
    var i := 0;
    while i < |numbers| - 1
      invariant 0 <= i <= |numbers| - 1
      invariant |result| == 2 * i
      invariant forall j :: 0 <= j < i ==> result[2 * j] == numbers[j]
      invariant forall j :: 0 <= j < i ==> result[2 * j + 1] == delimiter
    {
      result := result + [numbers[i], delimiter];
      i := i + 1;
    }
    result := result + [numbers[i]];
  }
}
