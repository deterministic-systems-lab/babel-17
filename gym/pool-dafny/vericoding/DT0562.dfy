//== preamble
ghost predicate all_zero(s: seq<int>)
{
  forall i: int :: 0 <= i && i < |s| ==> s[i] == 0
}

ghost predicate all_non_zero(s: seq<int>)
{
  forall i: int :: 0 <= i && i < |s| ==> s[i] != 0
}

ghost predicate exists_non_zero(s: seq<int>)
{
  exists i: int :: (0 <= i && i < |s|) && s[i] != 0
}

ghost predicate exists_zero(s: seq<int>)
{
  exists i: int :: (0 <= i && i < |s|) && s[i] == 0
}

ghost function count_non_zero_elements(s: seq<int>): int
  decreases |s|
{
  if |s| == 0 then 0 else (if s[0] != 0 then 1 else 0) + count_non_zero_elements(s[1..])
}
//== signature
method count_non_zero(a: vec<i64>) returns (count: i64)
  ensures count >= 0
  ensures count <= |a|
  ensures |a| == 0 ==> count == 0
  ensures all_zero(a) ==> count == 0
  ensures all_non_zero(a) ==> count == |a|
  ensures exists_non_zero(a) ==> count > 0
  ensures exists_zero(a) ==> count < |a|
  ensures count == count_non_zero_elements(a)
//== solution
lemma facts(s: seq<int>)
  ensures 0 <= count_non_zero_elements(s) <= |s|
  ensures all_zero(s) ==> count_non_zero_elements(s) == 0
  ensures all_non_zero(s) ==> count_non_zero_elements(s) == |s|
  ensures exists_non_zero(s) ==> count_non_zero_elements(s) > 0
  ensures exists_zero(s) ==> count_non_zero_elements(s) < |s|
  decreases |s|
{
  if |s| > 0 {
    var t := s[1..];
    facts(t);
    if all_zero(s) {
      assert forall i: int :: 0 <= i < |t| ==> t[i] == s[i + 1];
    }
    if all_non_zero(s) {
      assert forall i: int :: 0 <= i < |t| ==> t[i] == s[i + 1];
    }
    if exists_non_zero(s) && s[0] == 0 {
      var i :| (0 <= i && i < |s|) && s[i] != 0;
      assert t[i - 1] != 0;
    }
    if exists_zero(s) && s[0] != 0 {
      var i :| (0 <= i && i < |s|) && s[i] == 0;
      assert t[i - 1] == 0;
    }
  }
}

method count_non_zero(a: vec<i64>) returns (count: i64)
  ensures count >= 0
  ensures count <= |a|
  ensures |a| == 0 ==> count == 0
  ensures all_zero(a) ==> count == 0
  ensures all_non_zero(a) ==> count == |a|
  ensures exists_non_zero(a) ==> count > 0
  ensures exists_zero(a) ==> count < |a|
  ensures count == count_non_zero_elements(a)
{
  var c := 0;
  var i := |a|;
  while i > 0
    invariant 0 <= i <= |a|
    invariant 0 <= c <= |a| - i
    invariant c == count_non_zero_elements(a[i..])
    decreases i
  {
    i := i - 1;
    assert a[i..][1..] == a[i + 1..];
    if a[i] != 0 {
      c := c + 1;
    }
  }
  assert a[0..] == a;
  facts(a);
  count := c;
}
