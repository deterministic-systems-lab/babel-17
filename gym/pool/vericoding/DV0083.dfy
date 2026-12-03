// intent: /* This task requires writing a Dafny method that determines whether a given integer is divisible by 11. The method should return true if the number is divisible by 11 and false otherwise. -----Input----- The input consists of: n: An integer to check for divisibility by 11. -----Output----- The output is a Boolean value: Returns true if the input number is divisible by 11. Returns false if the input number is not divisible by 11. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0083 (verina verina_basic_3_task; MIT), solved by 5 of 8 models
//== preamble

//== signature
method IsDivisibleBy11(n: int) returns (result: bool)
    ensures result <==> (exists k: int :: k * 11 == n)
//== solution
method IsDivisibleBy11(n: int) returns (result: bool)
    ensures result <==> (exists k: int :: k * 11 == n)

{
  /* code modified by LLM (iteration 2): Fixed divisibility check and added assertion to help verifier */
  result := n % 11 == 0;
  if result {
    assert n / 11 * 11 == n;
    assert exists k: int :: k * 11 == n;
  } else {
    assert n % 11 != 0;
    assert forall k: int :: k * 11 != n;
  }
}
