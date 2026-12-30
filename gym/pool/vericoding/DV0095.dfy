// intent: /* This task requires writing a Dafny method that determines whether an array of integers contains at least one pair of consecutive numbers. The method should return true if there is any index where an element, when increased by one, equals the next element in the array. If no such consecutive pair exists, the method should return false. -----Input----- The input consists of: a: An array of integers (the array may be empty or non-empty). -----Output----- The output is a Boolean value: Returns true if there is at least one index where an element plus one equals the following element. Returns false if the array does not contain any consecutive numbers. -----Note----- There are no additional preconditions; the method will function correctly regardless of the array's size. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0095 (verina verina_basic_15_task; MIT), solved by 7 of 8 models
//== preamble

//== signature
method ContainsConsecutiveNumbers(a: seq<int>) returns (result: bool)
    ensures
        result <==> exists i :: 0 <= i < |a| - 1 && a[i] + 1 == a[i + 1]
//== solution
method ContainsConsecutiveNumbers(a: seq<int>) returns (result: bool)
    ensures
        result <==> exists i :: 0 <= i < |a| - 1 && a[i] + 1 == a[i + 1]

{
  result := false;
  if |a| <= 1 {
    return;
  }
  var i := 0;
  while i < |a| - 1
    invariant 0 <= i <= |a| - 1
    invariant !result ==> forall j :: 0 <= j < i ==> a[j] + 1 != a[j + 1]
    invariant result ==> exists j :: 0 <= j < |a| - 1 && a[j] + 1 == a[j + 1]
  {
    if a[i] + 1 == a[i + 1] {
      result := true;
      return;
    }
    i := i + 1;
  }
}
