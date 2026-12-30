// intent: Given a sequence of integers, partition it into two subsequences such that every element belongs to exactly one subsequence. Find the maximum possible value of B - C, where B is the sum of elements in the first subsequence and C is the sum of elements in the second subsequence.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0056 (apps apps_test_216; MIT), solved by 8 of 9 models
//== preamble
ghost function sum_abs(arr: seq<int>, i: int): int
    requires 0 <= i <= |arr|
    decreases |arr| - i
{
    if i == |arr| then 0
    else (if arr[i] >= 0 then arr[i] else -arr[i]) + sum_abs(arr, i + 1)
}

ghost predicate ValidInput(n: int, arr: seq<int>)
{
    0 <= n == |arr|
}
//== signature
method solve(n: int, arr: seq<int>) returns (result: int)
    requires ValidInput(n, arr)
    ensures result == sum_abs(arr, 0)
//== solution
lemma sum_abs_append(arr: seq<int>, i: int, j: int)
    requires 0 <= i <= j <= |arr|
    ensures sum_abs(arr, i) == sum_abs(arr[..j], i) + sum_abs(arr, j)
    decreases j - i
{
    if i == j {
        assert arr[..j] == arr[..i];
    } else {
        sum_abs_append(arr, i + 1, j);
    }
}

lemma sum_abs_extend(arr: seq<int>, i: int)
    requires 0 <= i < |arr|
    ensures sum_abs(arr[..i+1], 0) == sum_abs(arr[..i], 0) + (if arr[i] >= 0 then arr[i] else -arr[i])
{
    calc == {
        sum_abs(arr[..i+1], 0);
        == { sum_abs_append(arr[..i+1], 0, i); }
        sum_abs(arr[..i+1][..i], 0) + sum_abs(arr[..i+1], i);
        == { assert arr[..i+1][..i] == arr[..i]; }
        sum_abs(arr[..i], 0) + sum_abs(arr[..i+1], i);
        == { assert arr[..i+1][i] == arr[i]; }
        sum_abs(arr[..i], 0) + (if arr[i] >= 0 then arr[i] else -arr[i]) + sum_abs(arr[..i+1], i+1);
        == { assert i+1 == |arr[..i+1]|; }
        sum_abs(arr[..i], 0) + (if arr[i] >= 0 then arr[i] else -arr[i]) + 0;
        == 
        sum_abs(arr[..i], 0) + (if arr[i] >= 0 then arr[i] else -arr[i]);
    }
}

method solve(n: int, arr: seq<int>) returns (result: int)
    requires ValidInput(n, arr)
    ensures result == sum_abs(arr, 0)

{
    var i := 0;
    result := 0;
    
    while i < n
        invariant 0 <= i <= n
        invariant n == |arr|
        invariant result == sum_abs(arr[..i], 0)
    {
        var abs_val := if arr[i] >= 0 then arr[i] else -arr[i];
        
        sum_abs_extend(arr, i);
        
        result := result + abs_val;
        i := i + 1;
    }
    
    assert i == n;
    assert arr[..n] == arr;
}
