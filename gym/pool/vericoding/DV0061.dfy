// intent: /* This task requires writing a Dafny method that calculates how much rainwater would be trapped by a terrain represented as an array of heights. Imagine rainwater falls onto a terrain with varying elevation levels. The water can only be trapped between higher elevation points. Given an array of non-negative integers representing the elevation map where the width of each bar is 1 unit, calculate how much water can be trapped after it rains. Input: The input consists of one array: heights: An array of non-negative integers representing elevation levels. Output: The output is an integer: Returns the total amount of rainwater that can be trapped. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0061 (verina verina_advanced_62_task; MIT), solved by 5 of 8 models
//== preamble

//== signature
method Rain(heights: array<int>) returns (result: int)
    requires forall i :: 0 <= i < heights.Length ==> heights[i] >= 0
    ensures result >= 0
    ensures heights.Length < 3 ==> result == 0
//== solution
function MaxLeft(heights: array<int>, i: int): int
  requires 0 <= i < heights.Length
  reads heights
  decreases i
{
  if i == 0 then heights[0]
  else max(MaxLeft(heights, i-1), heights[i])
}

function MaxRight(heights: array<int>, i: int): int
  requires 0 <= i < heights.Length
  reads heights
  decreases heights.Length - i
{
  if i == heights.Length - 1 then heights[i]
  else max(heights[i], MaxRight(heights, i+1))
}

function max(a: int, b: int): int
{
  if a > b then a else b
}

function min(a: int, b: int): int
{
  if a < b then a else b
}

method Rain(heights: array<int>) returns (result: int)
    requires forall i :: 0 <= i < heights.Length ==> heights[i] >= 0
    ensures result >= 0
    ensures heights.Length < 3 ==> result == 0

{
  if heights.Length < 3 {
    result := 0;
    return;
  }
  
  result := 0;
  var i := 0;
  
  while i < heights.Length
    invariant 0 <= i <= heights.Length
    invariant result >= 0
  {
    var leftMax := MaxLeft(heights, i);
    var rightMax := MaxRight(heights, i);
    var water := min(leftMax, rightMax) - heights[i];
    if water > 0 {
      result := result + water;
    }
    i := i + 1;
  }
}
