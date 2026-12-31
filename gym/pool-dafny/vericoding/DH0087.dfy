//== preamble
ghost function sumc(s: seq<int>, p: seq<bool>): int
  requires |s| == |p|
  decreases |s|
{
  if |s| == 0 then 0 else (if p[0] then s[0] else 0) + sumc(s[1..], p[1..])
}

ghost function add_conditon(lst: seq<int>): seq<bool>
{
  seq(|lst|, i requires 0 <= i < |lst| => i % 2 == 1 && tmod(lst[i], 2) == 0)
}
//== signature
method add(v: vec<i64>) returns (r: i64)
  requires forall i: int :: ((0 <= i && i < |v|) && add_conditon(v)[i]) ==> in_i64(sumc(v[..i], add_conditon(v)[..i]) + v[i])
  ensures r == sumc(v, add_conditon(v))
//== solution
lemma sumc_snoc(s: seq<int>, p: seq<bool>, k: int)
  requires |s| == |p|
  requires 0 <= k < |s|
  ensures sumc(s[..k + 1], p[..k + 1]) == sumc(s[..k], p[..k]) + (if p[k] then s[k] else 0)
  decreases k
{
  if k == 0 {
    assert s[..1][1..] == [];
    assert p[..1][1..] == [];
  } else {
    sumc_snoc(s[1..], p[1..], k - 1);
    assert s[..k + 1][1..] == s[1..][..k];
    assert p[..k + 1][1..] == p[1..][..k];
    assert s[..k][1..] == s[1..][..k - 1];
    assert p[..k][1..] == p[1..][..k - 1];
  }
}

method add(v: vec<i64>) returns (r: i64)
  requires forall i: int :: ((0 <= i && i < |v|) && add_conditon(v)[i]) ==> in_i64(sumc(v[..i], add_conditon(v)[..i]) + v[i])
  ensures r == sumc(v, add_conditon(v))
{
  ghost var c := add_conditon(v);
  r := 0;
  var i := 0;
  while i < |v|
    invariant 0 <= i <= |v|
    invariant r == sumc(v[..i], c[..i])
  {
    assert c[i] == (i % 2 == 1 && tmod(v[i], 2) == 0);
    sumc_snoc(v, c, i);
    if i % 2 == 1 && tmod(v[i], 2) == 0 {
      r := r + v[i];
    }
    i := i + 1;
  }
  assert v[..i] == v;
  assert c[..i] == c;
}
