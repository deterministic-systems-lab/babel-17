// intent: Given an integer n, consider all integers from 0 to 10^n - 1, each padded with leading zeros to exactly n digits. A "block" is a maximal consecutive sequence of identical digits. For each length i from 1 to n, count the total number of blocks of length i across all these padded numbers. Output n integers modulo 998244353, where the i-th integer is the number of blocks of length i.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0359 (apps apps_test_1849; MIT), solved by 7 of 9 models
//== preamble
const MOD := 998244353

ghost predicate ValidInput(n: int)
{
  n >= 1
}

ghost function BlockCountFormula(n: int, i: int): int
  requires n >= 1 && 1 <= i <= n
{
  if i == n then 10
  else 
    ((2 * 9 * pow(10, n - i - 1, MOD) * 10) + 
     (if i < n - 1 then ((n - 1 - i) * 9 * 9 * pow(10, n - i - 2, MOD) * 10) else 0)) % MOD
}

ghost predicate ValidResult(result: seq<int>, n: int)
  requires n >= 1
{
  |result| == n &&
  (forall k :: 0 <= k < n ==> 0 <= result[k] < MOD) &&
  (n >= 1 ==> result[n-1] == 10) &&
  (forall i :: 0 <= i < n-1 ==> result[i] == BlockCountFormula(n, i+1))
}
//== signature
method solve(n: int) returns (result: seq<int>)
  requires ValidInput(n)
  ensures ValidResult(result, n)
//== solution
function pow(base: int, exp: int, mod: int): int
  requires mod > 0
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1
  else (base * pow(base, exp - 1, mod)) % mod
}

method solve(n: int) returns (result: seq<int>)
  requires ValidInput(n)
  ensures ValidResult(result, n)

{
  result := [];
  var i := 0;
  
  while i < n
    invariant 0 <= i <= n
    invariant |result| == i
    invariant forall k :: 0 <= k < i ==> 0 <= result[k] < MOD
    invariant i >= 1 && i <= n ==> result[i-1] == (if i == n then 10 else BlockCountFormula(n, i))
    invariant forall j :: 0 <= j < i && j < n-1 ==> result[j] == BlockCountFormula(n, j+1)
  {
    var val: int;
    if i == n - 1 {
      val := 10;
    } else {
      val := BlockCountFormula(n, i + 1);
    }
    result := result + [val];
    i := i + 1;
  }
}
