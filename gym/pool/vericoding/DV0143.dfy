// intent: /* The task is to determine whether there exists at least one pair of different floating-point numbers in a list such that the absolute difference between them is less than a given threshold. The focus is solely on deciding if such a pair is present in the list. Input: The input consists of: • numbers: A list of floating-point numbers. • threshold: A floating-point number representing the maximum allowed difference between two numbers for them to be considered "close." Output: The output is a boolean value: • true – if there exists at least one pair of distinct elements in the list such that the absolute difference between them is less than the threshold. • false – if for every possible pair of elements, the absolute difference is greater than or equal to the threshold. Note: It is assumed that the list of numbers is provided and that the threshold is non-negative. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0143 (verina verina_basic_63_task; MIT), solved by 6 of 8 models
//== preamble
ghost function AbsDiff(a: int, b: int): int
{
    if a >= b then a - b else b - a
}
//== signature
method HasCloseElements(numbers: array<int>, threshold: int) returns (result: bool)
    requires threshold >= 0
    ensures
        !result <==> (forall i: int, j: int :: 
            0 <= i < numbers.Length && 0 <= j < numbers.Length && i != j ==> 
            AbsDiff(numbers[i], numbers[j]) >= threshold)
//== solution
method HasCloseElements(numbers: array<int>, threshold: int) returns (result: bool)
    requires threshold >= 0
    ensures
        !result <==> (forall i: int, j: int :: 
            0 <= i < numbers.Length && 0 <= j < numbers.Length && i != j ==> 
            AbsDiff(numbers[i], numbers[j]) >= threshold)

{
  result := false;
  var i := 0;
  while i < numbers.Length
    invariant 0 <= i <= numbers.Length
    invariant !result <==> (forall p: int, q: int :: 0 <= p < i && 0 <= q < numbers.Length && p != q ==> AbsDiff(numbers[p], numbers[q]) >= threshold)
  {
    var j := 0;
    while j < numbers.Length
      invariant 0 <= j <= numbers.Length
      invariant !result <==> (forall p: int, q: int :: (0 <= p < i && 0 <= q < numbers.Length && p != q) || (p == i && 0 <= q < j && p != q) ==> AbsDiff(numbers[p], numbers[q]) >= threshold)
    {
      if i != j && AbsDiff(numbers[i], numbers[j]) < threshold {
        result := true;
        return;
      }
      j := j + 1;
    }
    i := i + 1;
  }
}
