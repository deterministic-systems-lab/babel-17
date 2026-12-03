// intent: /* This task requires writing a Dafny method that determines whether a given integer is even. In other words, the method should return true if the number is even and false if the number is odd. -----Input----- The input consists of: n: An integer. -----Output----- The output is a Boolean value: Returns true if the input number is even. Returns false if the input number is odd. -----Note----- There are no preconditions; the method will always work for any integer input. */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0106 (verina verina_basic_26_task; MIT), solved by 6 of 8 models
//== preamble

//== signature
method IsEven(n: int) returns (result: bool)
    ensures result <==> (n % 2 == 0)
//== solution
method IsEven(n: int) returns (result: bool)
    ensures result <==> (n % 2 == 0)

{
  result := n % 2 == 0;
}
