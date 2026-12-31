//== preamble
ghost function reverse_seq(s: seq<int>): seq<int>
{
  seq(|s|, i requires 0 <= i < |s| => s[(|s| - 1) - i])
}

ghost function compute_result(a: seq<int>): seq<int>
  requires |a| >= 1
{
  if |a| % 2 == 0
  then reverse_seq(seq(|a| / 2, i requires 0 <= i < |a| / 2 => a[2 * i + 1])) + seq(|a| / 2, i requires 0 <= i < |a| / 2 => a[2 * i])
  else reverse_seq(seq((|a| + 1) / 2, i requires 0 <= i < (|a| + 1) / 2 => a[2 * i])) + seq(|a| / 2, i requires 0 <= i < |a| / 2 => a[2 * i + 1])
}
//== signature
method solve(a: vec<i64>, n: i64) returns (result: vec<i64>)
  requires n >= 1
  requires |a| == n
  ensures |result| == n
  ensures result == compute_result(a)
//== solution
lemma even_case(a: seq<int>, r: seq<int>, m: int)
  requires |a| == 2 * m && m >= 1
  requires |r| == |a|
  requires forall i: int :: 0 <= i < |a| ==> r[i] == if i < m then a[(|a| - 1) - 2 * i] else a[2 * (i - m)]
  ensures r == compute_result(a)
{
  var o := seq(m, i requires 0 <= i < m => a[2 * i]);
  var e := seq(m, i requires 0 <= i < m => a[2 * i + 1]);
  assert |a| % 2 == 0 && |a| / 2 == m;
  assert compute_result(a) == reverse_seq(e) + o;
  var c := reverse_seq(e) + o;
  assert |c| == |a|;
  forall i | 0 <= i < |a|
    ensures r[i] == c[i]
  {
    if i < m {
      assert c[i] == e[(m - 1) - i];
    } else {
      assert c[i] == o[i - m];
    }
  }
  assert r == c;
}

lemma odd_case(a: seq<int>, r: seq<int>, m: int)
  requires |a| == 2 * m + 1 && m >= 0
  requires |r| == |a|
  requires forall i: int :: 0 <= i < |a| ==> r[i] == if i < m + 1 then a[(|a| - 1) - 2 * i] else a[1 + 2 * (i - (m + 1))]
  ensures r == compute_result(a)
{
  var h := m + 1;
  var o := seq(h, i requires 0 <= i < h => a[2 * i]);
  var e := seq(m, i requires 0 <= i < m => a[2 * i + 1]);
  assert (|a| + 1) / 2 == h && |a| / 2 == m;
  assert |a| % 2 == 1;
  assert compute_result(a) == reverse_seq(o) + e;
  var c := reverse_seq(o) + e;
  assert |c| == |a|;
  forall i | 0 <= i < |a|
    ensures r[i] == c[i]
  {
    if i < h {
      assert c[i] == o[(h - 1) - i];
    } else {
      assert c[i] == e[i - h];
    }
  }
  assert r == c;
}

method solve(a: vec<i64>, n: i64) returns (result: vec<i64>)
  requires n >= 1
  requires |a| == n
  ensures |result| == n
  ensures result == compute_result(a)
{
  var m := n / 2;
  var p := n % 2;
  assert n == 2 * m + p && 0 <= p <= 1;
  var h := n - m;
  result := seq(n, i requires 0 <= i < n => if i < h then a[(n - 1) - 2 * i] else a[p + 2 * (i - h)]);
  if p == 0 {
    even_case(a, result, m);
  } else {
    odd_case(a, result, m);
  }
}
