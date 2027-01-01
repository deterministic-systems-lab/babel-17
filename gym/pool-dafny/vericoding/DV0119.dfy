//== preamble
//== signature
method rotate_right(l: vec<i64>, n: i64) returns (result: vec<i64>)
  requires n >= 0
  ensures |result| == |l|
  ensures |l| == 0 || (forall i: int :: 0 <= i < |l| ==> result[i] == l[(i - n % |l| + |l|) % |l|])
//== solution
lemma wrap(x: int, m: int)
  requires 0 <= x < 2 * m
  ensures x % m == if x >= m then x - m else x
{
  var y := if x >= m then x - m else x;
  var q := if x >= m then 1 else 0;
  assert x == m * q + y && 0 <= y < m;
}

method rotate_right(l: vec<i64>, n: i64) returns (result: vec<i64>)
  requires n >= 0
  ensures |result| == |l|
  ensures |l| == 0 || (forall i: int :: 0 <= i < |l| ==> result[i] == l[(i - n % |l| + |l|) % |l|])
{
  var m := |l|;
  if m == 0 {
    return [];
  }
  var r := n % m;
  result := seq(m, i requires 0 <= i < m => l[if i >= r then i - r else i - r + m]);
  forall i: int | 0 <= i < m
    ensures result[i] == l[(i - r + m) % m]
  {
    wrap(i - r + m, m);
  }
}
