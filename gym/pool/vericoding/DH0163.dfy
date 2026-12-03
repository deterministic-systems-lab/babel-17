// intent: function_signature: method generate_integers(a : int, b : int) returns (result: seq<int>) Generate elements. Ensures: the condition holds for all values; the condition holds for all values.
// difficulty: vericoding
// source: vericoding 387cd6999679 DH0163 (humaneval humaneval_163_generate_integers__generate_integers; MIT), solved by 6 of 9 models
//== preamble

//== signature
method generate_integers(a : int, b : int) returns (result: seq<int>)
  ensures forall i :: 0 <= i < |result| ==> result[i] in {2, 4, 6, 8}
  ensures forall i :: 0 <= i < |result| - 1 ==> result[i] < result[i + 1]
  ensures forall x :: x in result ==> (x >= a && x <= b) || (x >= b && x <= a)
  ensures forall x :: x in {2, 4, 6, 8} && ((x >= a && x <= b) || (x >= b && x <= a)) ==> x in result
//== solution
method generate_integers(a : int, b : int) returns (result: seq<int>)
  ensures forall i :: 0 <= i < |result| ==> result[i] in {2, 4, 6, 8}
  ensures forall i :: 0 <= i < |result| - 1 ==> result[i] < result[i + 1]
  ensures forall x :: x in result ==> (x >= a && x <= b) || (x >= b && x <= a)
  ensures forall x :: x in {2, 4, 6, 8} && ((x >= a && x <= b) || (x >= b && x <= a)) ==> x in result

{
  var lower := if a <= b then a else b;
  var upper := if a <= b then b else a;
  result := [];
  
  if lower <= 2 && 2 <= upper {
    result := result + [2];
  }
  if lower <= 4 && 4 <= upper {
    result := result + [4];
  }
  if lower <= 6 && 6 <= upper {
    result := result + [6];
  }
  if lower <= 8 && 8 <= upper {
    result := result + [8];
  }
}
