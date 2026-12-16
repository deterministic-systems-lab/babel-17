// intent: Given a positive integer x, find the positive integer not exceeding x that has the maximum sum of digits. If multiple such integers exist, return the largest one.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0000 (apps apps_test_1; MIT), solved by 7 of 9 models
//== preamble
ghost function intToDigits(x: int): seq<int>
  requires x >= 0
{
  if x == 0 then [0]
  else intToDigitsHelper(x)
}

ghost function intToDigitsHelper(x: int): seq<int>
  requires x > 0
  decreases x
{
  if x < 10 then [x]
  else intToDigitsHelper(x / 10) + [x % 10]
}

ghost function digitSum(digits: seq<int>): int
{
  if |digits| == 0 then 0
  else digits[0] + digitSum(digits[1..])
}

ghost predicate ValidInput(x: int)
{
  x >= 1
}

ghost predicate ValidResult(x: int, result: int)
  requires ValidInput(x)
{
  result > 0 &&
  result <= x &&
  (forall y :: 1 <= y <= x ==> digitSum(intToDigits(y)) <= digitSum(intToDigits(result))) &&
  (forall y :: 1 <= y <= x && digitSum(intToDigits(y)) == digitSum(intToDigits(result)) ==> y <= result)
}
//== signature
method solve(x: int) returns (result: int)
  requires ValidInput(x)
  ensures ValidResult(x, result)
//== solution
lemma DigitSumPositive(n: int)
  requires n >= 1
  ensures digitSum(intToDigits(n)) > 0
{
  if n < 10 {
    assert intToDigits(n) == intToDigitsHelper(n) == [n];
    assert digitSum([n]) == n > 0;
  } else {
    var digits := intToDigits(n);
    assert digits == intToDigitsHelper(n);
    DigitSumHelperPositive(n);
  }
}

lemma DigitSumHelperPositive(n: int) 
  requires n > 0
  ensures digitSum(intToDigitsHelper(n)) > 0
{
  if n < 10 {
    assert intToDigitsHelper(n) == [n];
    assert digitSum([n]) == n + digitSum([]) == n + 0 == n;
    assert n > 0;
  } else {
    var lastDigit := n % 10;
    var rest := n / 10;
    assert rest > 0;
    assert lastDigit >= 0;
    
    DigitSumHelperPositive(rest);
    assert digitSum(intToDigitsHelper(rest)) > 0;
    
    assert intToDigitsHelper(n) == intToDigitsHelper(rest) + [lastDigit];
    DigitSumConcat(intToDigitsHelper(rest), [lastDigit]);
    assert digitSum(intToDigitsHelper(n)) == digitSum(intToDigitsHelper(rest)) + digitSum([lastDigit]);
    assert digitSum([lastDigit]) == lastDigit >= 0;
    assert digitSum(intToDigitsHelper(n)) >= digitSum(intToDigitsHelper(rest)) > 0;
  }
}

lemma DigitSumConcat(s1: seq<int>, s2: seq<int>)
  ensures digitSum(s1 + s2) == digitSum(s1) + digitSum(s2)
{
  if |s1| == 0 {
    assert s1 + s2 == s2;
  } else {
    assert (s1 + s2)[0] == s1[0];
    assert (s1 + s2)[1..] == s1[1..] + s2;
    DigitSumConcat(s1[1..], s2);
  }
}

method solve(x: int) returns (result: int)
  requires ValidInput(x)
  ensures ValidResult(x, result)

{
  result := 1;
  var maxSum := digitSum(intToDigits(1));
  var i := 2;
  
  while i <= x
    invariant 1 <= result <= i - 1
    invariant i >= 2
    invariant i <= x + 1
    invariant maxSum == digitSum(intToDigits(result))
    invariant forall y :: 1 <= y < i ==> digitSum(intToDigits(y)) <= maxSum
    invariant forall y :: 1 <= y < i && digitSum(intToDigits(y)) == maxSum ==> y <= result
  {
    var currentSum := digitSum(intToDigits(i));
    if currentSum > maxSum || (currentSum == maxSum && i > result) {
      result := i;
      maxSum := currentSum;
    }
    i := i + 1;
  }
  
  DigitSumPositive(result);
}
