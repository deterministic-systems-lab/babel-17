// intent: /* This task requires writing a Dafny method that takes an array of integers and returns a new array. For each index i in the input array, the output at i is equal to the product of all numbers in the array except the number at index i. The solution must run in O(n) time without using the division operation. The input is an array of integers. For example, [1,2,3,4]. The output is an array of integers where each element at index i is the product of every input element except the one at that index. For example, for the input [1,2,3,4], the output should be [24,12,8,6]. Each intermediate product is guaranteed to fit in a 32-bit integer. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0060 (verina verina_advanced_61_task; MIT), solved by 1 of 8 models
//== preamble
/* Helper: Product of a sequence of integers */
ghost function ListProduct(nums: seq<int>): int
    decreases |nums|
{
    if |nums| == 0 then 1 else nums[0] * ListProduct(nums[1..])
}
//== signature
method ProductExceptSelf(nums: array<int>) returns (result: array<int>)
    ensures
        result.Length == nums.Length
    ensures
        forall i :: 0 <= i < nums.Length ==> 
            result[i] == ListProduct(nums[..i]) * ListProduct(nums[i+1..])
//== solution
/* helper modified by LLM (iteration 2): Added lemma to prove list product property for sequence concatenation */
lemma ListProductConcat(a: seq<int>, b: seq<int>)
    ensures ListProduct(a + b) == ListProduct(a) * ListProduct(b)
{
    if |a| == 0 {
        assert a + b == b;
    } else {
        assert (a + b)[0] == a[0];
        assert (a + b)[1..] == a[1..] + b;
        ListProductConcat(a[1..], b);
    }
}

method ProductExceptSelf(nums: array<int>) returns (result: array<int>)
    ensures
        result.Length == nums.Length
    ensures
        forall i :: 0 <= i < nums.Length ==> 
            result[i] == ListProduct(nums[..i]) * ListProduct(nums[i+1..])

/* code modified by LLM (iteration 2): Fixed loop invariants and added lemma calls to maintain verification */
{
    result := new int[nums.Length];
    
    if nums.Length == 0 {
        return;
    }
    
    // First pass: compute prefix products
    var prefixProduct := 1;
    for i := 0 to nums.Length
        invariant 0 <= i <= nums.Length
        invariant prefixProduct == ListProduct(nums[..i])
        invariant forall j :: 0 <= j < i ==> result[j] == ListProduct(nums[..j])
    {
        result[i] := prefixProduct;
        if i < nums.Length {
            assert nums[..i+1] == nums[..i] + [nums[i]];
            ListProductConcat(nums[..i], [nums[i]]);
            prefixProduct := prefixProduct * nums[i];
        }
    }
    
    // Second pass: multiply by suffix products
    var suffixProduct := 1;
    var k := nums.Length - 1;
    while k >= 0
        invariant -1 <= k < nums.Length
        invariant suffixProduct == ListProduct(nums[k+1..])
        invariant forall j :: k < j < nums.Length ==> result[j] == ListProduct(nums[..j]) * ListProduct(nums[j+1..])
        invariant forall j :: 0 <= j <= k ==> result[j] == ListProduct(nums[..j])
    {
        assert nums[..k+1] == nums[..k] + [nums[k]];
        ListProductConcat(nums[..k], [nums[k]]);
        result[k] := result[k] * suffixProduct;
        suffixProduct := suffixProduct * nums[k];
        k := k - 1;
    }
}
