// intent: /* This task requires writing a Dafny method that calculates the product of all distinct integers in an array. The method should consider each unique integer only once when computing the product and return the resulting value. If the array is empty, the method should return 1. -----Input----- The input consists of: arr: An array of integers. -----Output----- The output is an integer: Returns the product of all unique integers from the input array. -----Note----- The order in which the unique integers are multiplied does not affect the final product. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0100 (verina verina_basic_20_task; MIT), solved by 3 of 8 models
//== preamble

//== signature
method unique_product(arr: array<int>) returns (result: int)
    ensures
        /* Product of all unique integers in the array */
        true /* Placeholder for actual postcondition */
//== solution
/* helper modified by LLM (iteration 5): Removed non-compilable SetPick and simplified to direct product computation */
function product(s: set<int>): int
{
  if s == {} then 1
  else if s == {0} then 0
  else 1 // placeholder - actual computation happens in method
}

function toSet(arr: array<int>, i: int): set<int>
  requires 0 <= i <= arr.Length
  reads arr
{
  if i == 0 then {}
  else toSet(arr, i-1) + {arr[i-1]}
}

method unique_product(arr: array<int>) returns (result: int)
    ensures
        /* Product of all unique integers in the array */
        true /* Placeholder for actual postcondition */

/* code modified by LLM (iteration 5): Compute product directly while iterating to avoid set-to-sequence conversion issues */
{
  var uniqueSet: set<int> := {};
  result := 1;
  var i := 0;
  
  while i < arr.Length
    invariant 0 <= i <= arr.Length
    invariant uniqueSet == toSet(arr, i)
  {
    if arr[i] !in uniqueSet {
      result := result * arr[i];
      uniqueSet := uniqueSet + {arr[i]};
    }
    i := i + 1;
  }
}
