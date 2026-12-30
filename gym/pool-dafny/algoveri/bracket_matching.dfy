//== preamble
ghost function char_weight(c: int): int
{
  if c == 40 then 1 else if c == 41 then -1 else 0
}

ghost function total_weight(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else char_weight(s[0]) + total_weight(s[1..])
}

ghost predicate valid_prefix_weights(s: seq<int>)
{
  forall i: int :: 0 <= i <= |s| ==> total_weight(s[..i]) >= 0
}

ghost predicate is_matched(s: seq<int>)
{
  total_weight(s) == 0 && valid_prefix_weights(s)
}
//== signature
method bracket_match(s: vec<i64>) returns (res: bool)
  requires |s| <= 1000000
  ensures res == is_matched(s)
//== solution
lemma weight_snoc(t: seq<int>, x: int)
  ensures total_weight(t + [x]) == total_weight(t) + char_weight(x)
  decreases |t|
{
  if |t| == 0 {
    assert t + [x] == [x];
    assert [x][1..] == [];
  } else {
    assert (t + [x])[1..] == t[1..] + [x];
    weight_snoc(t[1..], x);
  }
}

method bracket_match(s: vec<i64>) returns (res: bool)
  requires |s| <= 1000000
  ensures res == is_matched(s)
{
  var bal := 0;
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant bal == total_weight(s[..i])
    invariant forall j: int :: 0 <= j <= i ==> total_weight(s[..j]) >= 0
  {
    assert s[..i + 1] == s[..i] + [s[i]];
    weight_snoc(s[..i], s[i]);
    if s[i] == 40 {
      bal := bal + 1;
    } else if s[i] == 41 {
      bal := bal - 1;
    }
    if bal < 0 {
      assert total_weight(s[..i + 1]) < 0;
      return false;
    }
    i := i + 1;
  }
  assert s[..|s|] == s;
  return bal == 0;
}
