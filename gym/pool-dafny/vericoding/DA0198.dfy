//== preamble
ghost function max_prefix(s: seq<int>, i: int): int
  requires 0 <= i && i < |s|
  decreases i
{
  // the port calls max_prefix(s, i - 1) twice here; bound once with var, since check 4 compiles
  // this and the port's form takes exponential time there
  if i == 0 then s[0]
  else
    var prev := max_prefix(s, i - 1);
    if s[i] > prev then s[i] else prev
}

ghost function max_seq(s: seq<int>): int
  requires |s| > 0
  decreases |s|
{
  // the port calls max_seq(s[..|s| - 1]) twice here; bound once with var, as in max_prefix
  if |s| == 1 then s[0]
  else
    var rest := max_seq(s[..|s| - 1]);
    if s[|s| - 1] > rest then s[|s| - 1] else rest
}

ghost function s1(n: int, p: int, a: seq<int>): seq<int>
  requires n >= 0 && |a| == n
{
  seq(n, i requires 0 <= i < n => a[i] * p)
}

ghost function s2(n: int, p: int, q: int, a: seq<int>): seq<int>
  requires n >= 0 && |a| == n
{
  seq(n, i requires 0 <= i < n => max_prefix(s1(n, p, a), i) + a[i] * q)
}

ghost function s3(n: int, p: int, q: int, r: int, a: seq<int>): seq<int>
  requires n >= 0 && |a| == n
{
  seq(n, i requires 0 <= i < n => max_prefix(s2(n, p, q, a), i) + a[i] * r)
}

ghost function max_expression(n: int, p: int, q: int, r: int, a: seq<int>): int
  requires n > 0
  requires |a| == n
{
  max_seq(s3(n, p, q, r, a))
}
//== signature
method solve(a: vec<i64>, n: i64, p: i64, q: i64, r: i64) returns (result: i64)
  requires |a| == n
  requires n > 0
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * p)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * q)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * r)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(s2(n, p, q, a)[i])
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(s3(n, p, q, r, a)[i])
  ensures result == max_expression(n, p, q, r, a)
//== solution
lemma max_seq_step(s: seq<int>, i: int)
  requires 1 <= i < |s|
  ensures max_seq(s[..i + 1]) == (if s[i] > max_seq(s[..i]) then s[i] else max_seq(s[..i]))
{
  assert |s[..i + 1]| == i + 1;
  assert s[..i + 1][..i] == s[..i];
  assert s[..i + 1][i] == s[i];
}

method solve(a: vec<i64>, n: i64, p: i64, q: i64, r: i64) returns (result: i64)
  requires |a| == n
  requires n > 0
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * p)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * q)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(a[i] * r)
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(s2(n, p, q, a)[i])
  requires forall i: int :: (0 <= i && i < n) ==> in_i64(s3(n, p, q, r, a)[i])
  ensures result == max_expression(n, p, q, r, a)
{
  ghost var t1 := s1(n, p, a);
  ghost var t2 := s2(n, p, q, a);
  ghost var t3 := s3(n, p, q, r, a);
  assert |t1| == n && |t2| == n && |t3| == n;
  assert t2[0] == max_prefix(t1, 0) + a[0] * q;
  assert t3[0] == max_prefix(t2, 0) + a[0] * r;
  assert t3[..1] == [t3[0]];
  var m1: int := a[0] * p;
  var m2: int := m1 + a[0] * q;
  var m3: i64 := m2 + a[0] * r;
  var i := 1;
  while i < n
    invariant 1 <= i <= n
    invariant m1 == max_prefix(t1, i - 1)
    invariant m2 == max_prefix(t2, i - 1)
    invariant m3 == max_seq(t3[..i])
    decreases n - i
  {
    assert t1[i] == a[i] * p;
    var v1 := a[i] * p;
    if v1 > m1 {
      m1 := v1;
    }
    assert m1 == max_prefix(t1, i);
    assert t2[i] == max_prefix(t1, i) + a[i] * q;
    var v2 := m1 + a[i] * q;
    if v2 > m2 {
      m2 := v2;
    }
    assert m2 == max_prefix(t2, i);
    assert t3[i] == max_prefix(t2, i) + a[i] * r;
    max_seq_step(t3, i);
    var v3 := m2 + a[i] * r;
    if v3 > m3 {
      m3 := v3;
    }
    i := i + 1;
  }
  assert t3[..n] == t3;
  result := m3;
}
