//== preamble
//== signature
method intersect1d(ar1: vec<i64>, ar2: vec<i64>) returns (result: vec<i64>)
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] in ar1 && result[i] in ar2
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] < result[j]
  ensures forall val: int :: val in ar1 && val in ar2 ==> val in result
//== solution
ghost predicate strict(s: seq<int>)
{
  forall i: int, j: int :: ((0 <= i && i < j) && j < |s|) ==> s[i] < s[j]
}

lemma insert_strict(r: seq<int>, p: int, x: int)
  requires strict(r) && 0 <= p <= |r|
  requires forall k: int :: 0 <= k < p ==> r[k] < x
  requires p < |r| ==> x < r[p]
  ensures strict(r[..p] + [x] + r[p..])
{
  var out := r[..p] + [x] + r[p..];
  assert |out| == |r| + 1;
  forall i: int, j: int | (0 <= i && i < j) && j < |out|
    ensures out[i] < out[j]
  {
    var vi := if i < p then r[i] else if i == p then x else r[i - 1];
    var vj := if j < p then r[j] else if j == p then x else r[j - 1];
    assert out[i] == vi;
    assert out[j] == vj;
    if j < p {
      assert r[i] < r[j];
    } else if j == p {
      assert r[i] < x;
    } else if i < p {
      assert r[i] < x;
      assert x < r[p] && (p == j - 1 || r[p] < r[j - 1]);
    } else if i == p {
      assert x < r[p] && (p == j - 1 || r[p] < r[j - 1]);
    } else {
      assert r[i - 1] < r[j - 1];
    }
  }
}

lemma insert_members(r: seq<int>, p: int, x: int)
  requires 0 <= p <= |r|
  ensures forall v: int :: v in r[..p] + [x] + r[p..] <==> v in r || v == x
{
  assert r == r[..p] + r[p..];
}

method insert_sorted(r: seq<i64>, x: i64) returns (out: seq<i64>)
  requires strict(r)
  requires x !in r
  ensures |out| == |r| + 1
  ensures strict(out)
  ensures forall v: int :: v in out <==> v in r || v == x
{
  var p := 0;
  while p < |r| && r[p] < x
    invariant 0 <= p <= |r|
    invariant forall k: int :: 0 <= k < p ==> r[k] < x
    decreases |r| - p
  {
    p := p + 1;
  }
  if p < |r| {
    assert r[p] != x;
  }
  insert_strict(r, p, x);
  insert_members(r, p, x);
  out := r[..p] + [x] + r[p..];
}

method intersect1d(ar1: vec<i64>, ar2: vec<i64>) returns (result: vec<i64>)
  ensures forall i: int :: 0 <= i && i < |result| ==> result[i] in ar1 && result[i] in ar2
  ensures forall i: int, j: int :: ((0 <= i && i < j) && j < |result|) ==> result[i] < result[j]
  ensures forall val: int :: val in ar1 && val in ar2 ==> val in result
{
  var r: seq<i64> := [];
  var i := 0;
  while i < |ar1|
    invariant 0 <= i <= |ar1|
    invariant |r| <= i
    invariant strict(r)
    invariant forall v: int :: v in r ==> v in ar1 && v in ar2
    invariant forall v: int :: v in ar1[..i] && v in ar2 ==> v in r
    decreases |ar1| - i
  {
    var x := ar1[i];
    if x in ar2 && x !in r {
      r := insert_sorted(r, x);
    }
    assert ar1[..i + 1] == ar1[..i] + [x];
    i := i + 1;
  }
  assert ar1[..i] == ar1;
  result := r;
}
