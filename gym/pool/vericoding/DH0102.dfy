// intent: This task involves implementing a method to find the largest even integer in a given range [x, y] inclusive, where x and y are positive integers. If no even integer exists in the range, the method should return -1.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0102 (humaneval humaneval_102; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(x: int, y: int) {
    x > 0 && y > 0
}

ghost predicate NoEvenInRange(x: int, y: int) {
    forall i :: x <= i <= y ==> i % 2 != 0
}

ghost predicate IsLargestEvenInRange(x: int, y: int, result: int) {
    result % 2 == 0 && 
    x <= result <= y && 
    (forall i :: x <= i <= y && i % 2 == 0 ==> i <= result)
}

ghost predicate CorrectResult(x: int, y: int, result: int) {
    if x > y then 
        result == -1
    else
        (result == -1 && NoEvenInRange(x, y)) ||
        IsLargestEvenInRange(x, y, result)
}
//== signature
method ChooseNum(x: int, y: int) returns (result: int)
    requires ValidInput(x, y)
    ensures CorrectResult(x, y, result)
//== solution
method ChooseNum(x: int, y: int) returns (result: int)
    requires ValidInput(x, y)
    ensures CorrectResult(x, y, result)

{
  /* code modified by LLM (iteration 5): Fixed decreases clause to handle both conditions */
  if x > y {
    result := -1;
  } else {
    result := -1;
    var found := false;
    var i := y;
    while i >= x && !found
      decreases if found then 0 else i - x + 1
      invariant x - 1 <= i <= y
      invariant !found ==> result == -1
      invariant !found ==> forall j :: i < j <= y ==> j % 2 != 0
      invariant found ==> result % 2 == 0 && x <= result <= y
      invariant found ==> forall j :: result < j <= y ==> j % 2 != 0
      invariant found ==> IsLargestEvenInRange(x, y, result)
    {
      if i % 2 == 0 {
        result := i;
        found := true;
      } else {
        i := i - 1;
      }
    }
    assert !found ==> i < x;
    assert !found ==> forall j :: x <= j <= y ==> j % 2 != 0;
  }
}
