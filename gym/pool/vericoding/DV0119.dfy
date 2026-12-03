// intent: /* This task requires writing a Dafny method that rotates a list of integers to the right by a specified number of positions. The method should produce a new list where each element is shifted to the right while preserving the original list's length. -----Input----- The input consists of: • l: A list of integers. • n: A non-negative natural number that indicates the number of positions by which to rotate the list. -----Output----- The output is a list of integers: • Returns a list with the same length as the input list, where the elements have been rotated to the right by n positions. -----Note----- • The precondition requires that n is non-negative. • If the input list is empty, it should be returned unchanged. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0119 (verina verina_basic_39_task; MIT), solved by 5 of 8 models
//== preamble

//== signature
method RotateRight(l: array<int>, n: nat) returns (result: array<int>)
    ensures
        result.Length == l.Length &&
        (l.Length == 0 || forall i :: 0 <= i < l.Length ==> 
            var len := l.Length;
            var rotatedIndex := ((i - n + len) % len);
            result[i] == l[rotatedIndex])
//== solution
function Abs(x: int): int { if x >= 0 then x else -x }

method RotateRight(l: array<int>, n: nat) returns (result: array<int>)
    ensures
        result.Length == l.Length &&
        (l.Length == 0 || forall i :: 0 <= i < l.Length ==> 
            var len := l.Length;
            var rotatedIndex := ((i - n + len) % len);
            result[i] == l[rotatedIndex])

{
  result := new int[l.Length];
  var len := l.Length;
  if len == 0 {
    return;
  }
  var i := 0;
  while i < len
    invariant 0 <= i <= len
    invariant forall k :: 0 <= k < i ==> result[k] == l[((k - n + len) % len)]
    decreases len - i
  {
    result[i] := l[((i - n + len) % len)];
    i := i + 1;
  }
}
