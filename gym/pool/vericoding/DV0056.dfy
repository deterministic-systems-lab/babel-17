// intent: /* This task requires writing a Dafny method that finds the next greater element for a given array of numbers. The next greater element for an element x is defined as the first element greater than x that appears to the right of x in the array. Given two distinct 0-indexed integer arrays `nums1` and `nums2`, where `nums1` is a subset of `nums2`, the method should determine the next greater element for each value in `nums1` as it appears in `nums2`. All integers in both arrays are unique, and the length constraints are. Input: The input consists of two arrays of integers: nums1: An array of integers, which is a subset of nums2. nums2: An array of integers containing all elements from nums1 and possibly additional elements. Output: The output is an array of integers: - An array of the same length as nums1. - For each element nums1[i], the corresponding output element is: - The next greater element of nums1[i] in nums2 if one exists - -1 if there is no next greater element */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0056 (verina verina_advanced_57_task; MIT), solved by 5 of 8 models
//== preamble

//== signature
method NextGreaterElement(nums1: array<int>, nums2: array<int>) returns (result: array<int>)
    requires
        forall i, j :: 0 <= i < nums1.Length && 0 <= j < nums1.Length && i != j ==> nums1[i] != nums1[j]
    requires
        forall i, j :: 0 <= i < nums2.Length && 0 <= j < nums2.Length && i != j ==> nums2[i] != nums2[j]
    ensures
        result.Length == nums1.Length
//== solution
method NextGreaterElement(nums1: array<int>, nums2: array<int>) returns (result: array<int>)
    requires
        forall i, j :: 0 <= i < nums1.Length && 0 <= j < nums1.Length && i != j ==> nums1[i] != nums1[j]
    requires
        forall i, j :: 0 <= i < nums2.Length && 0 <= j < nums2.Length && i != j ==> nums2[i] != nums2[j]
    ensures
        result.Length == nums1.Length

{
  result := new int[nums1.Length];
  var i := 0;
  while i < nums1.Length
    invariant 0 <= i <= nums1.Length
    invariant result.Length == nums1.Length
  {
    var idx := -1;
    var j := 0;
    while j < nums2.Length
      invariant 0 <= j <= nums2.Length
    {
      if nums2[j] == nums1[i] {
        idx := j;
        break;
      }
      j := j + 1;
    }
    
    if idx == -1 {
      result[i] := -1;
    } else {
      var nextGreater := -1;
      var k := idx + 1;
      while k < nums2.Length
        invariant idx < k <= nums2.Length
      {
        if nums2[k] > nums2[idx] {
          nextGreater := nums2[k];
          break;
        }
        k := k + 1;
      }
      result[i] := nextGreater;
    }
    i := i + 1;
  }
}
