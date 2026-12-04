// intent: /* This task requires writing a Dafny method that's goal is to determine the minimum number of adjacent swaps needed to make the array semi-ordered. You may repeatedly swap 2 adjacent elements in the array. A permutation is called semi-ordered if the first number equals 1 and the last number equals n. Input: The input consists of: - nums: An array of integers. Output: The output is an integer. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0069 (verina verina_advanced_70_task; MIT), solved by 6 of 8 models
//== preamble

//== signature
method SemiOrderedPermutation(nums: array<int>) returns (result: int)
    ensures 
        result >= 0
//== solution
method SemiOrderedPermutation(nums: array<int>) returns (result: int)
    ensures 
        result >= 0

{
    /* code modified by LLM (iteration 2): ensure result is always non-negative */
    if nums.Length == 0 {
        result := 0;
        return;
    }
    
    var pos1 := 0;
    var posN := 0;
    
    for i := 0 to nums.Length
    {
        if nums[i] == 1 {
            pos1 := i;
        }
        if nums[i] == nums.Length {
            posN := i;
        }
    }
    
    if pos1 < posN {
        result := pos1 + (nums.Length - 1 - posN);
    } else if pos1 > posN {
        result := pos1 + (nums.Length - 1 - posN) - 1;
    } else {
        result := 0;
    }
    
    if result < 0 {
        result := 0;
    }
}
