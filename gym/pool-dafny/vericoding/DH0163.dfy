//== preamble
//== signature
method generate_integers(a: i64, b: i64) returns (result: vec<i64>)
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] in {2, 4, 6, 8}
  ensures forall i: int :: 0 <= i && i < |result| - 1 ==> result[i] < result[i + 1]
  ensures forall x: int :: x in result ==> (x >= a && x <= b) || (x >= b && x <= a)
  ensures forall x: int :: x in {2, 4, 6, 8} && ((x >= a && x <= b) || (x >= b && x <= a)) ==> x in result
//== solution
method generate_integers(a: i64, b: i64) returns (result: vec<i64>)
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] in {2, 4, 6, 8}
  ensures forall i: int :: 0 <= i && i < |result| - 1 ==> result[i] < result[i + 1]
  ensures forall x: int :: x in result ==> (x >= a && x <= b) || (x >= b && x <= a)
  ensures forall x: int :: x in {2, 4, 6, 8} && ((x >= a && x <= b) || (x >= b && x <= a)) ==> x in result
{
  var lo := if a <= b then a else b;
  var hi := if a <= b then b else a;
  var r: seq<i64> := [];
  if lo <= 2 && 2 <= hi {
    r := r + [2];
  }
  if lo <= 4 && 4 <= hi {
    r := r + [4];
  }
  if lo <= 6 && 6 <= hi {
    r := r + [6];
  }
  if lo <= 8 && 8 <= hi {
    r := r + [8];
  }
  result := r;
}
