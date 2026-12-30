// intent: /* This task requires writing a Dafny method that multiplies two integers. The method should return the product of the two input numbers. -----Input----- The input consists of: a: The first integer. b: The second integer. -----Output----- The output is an integer: Returns the product of the two input integers (a * b). */
// difficulty: vericoding
// source: vericoding 387cd6999679 DV0085 (verina verina_basic_5_task; MIT), solved by 7 of 8 models
//== preamble

//== signature
method multiply(a: int, b: int) returns (result: int)
    ensures result == a * b
//== solution
method multiply(a: int, b: int) returns (result: int)
    ensures result == a * b

{
    result := a * b;
}
