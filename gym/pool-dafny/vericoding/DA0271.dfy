//== preamble
ghost function count_occurrences(s: seq<int>, value: int): int
  decreases |s|
{
  if |s| == 0 then 0 else (if s[0] == value then 1 else 0) + count_occurrences(s[1..], value)
}

ghost predicate correct_result(n: int, squares: seq<int>, result: int)
{
  (0 <= result && result <= |squares|)
  && ((forall col: int :: 1 <= col && col <= n ==> result <= count_occurrences(squares, col))
      && (exists col: int :: (1 <= col && col <= n) && result == count_occurrences(squares, col)))
}
//== signature
method solve(n: i64, squares: vec<i64>, m: i64) returns (result: i64)
  requires n >= 1
  requires n <= 1000
  requires |squares| == m
  requires m >= 1
  requires m <= 1000
  requires forall i: int :: 0 <= i && i < |squares| ==> 1 <= squares[i] && squares[i] <= n
  ensures correct_result(n, squares, result)
//== solution
// the port's second spec, count_of, as a helper
method count_of(s: vec<i64>, v: i64) returns (c: i64)
  ensures c == count_occurrences(s, v)
  ensures 0 <= c && c <= |s|
{
  var cnt: int := 0;
  var i: int := |s|;
  assert s[i..] == [];
  while i > 0
    invariant 0 <= i <= |s|
    invariant cnt == count_occurrences(s[i..], v)
    invariant 0 <= cnt <= |s| - i
    decreases i
  {
    i := i - 1;
    assert s[i..][1..] == s[i + 1..];
    if s[i] == v {
      cnt := cnt + 1;
    }
  }
  assert s[0..] == s;
  c := cnt;
}

method solve(n: i64, squares: vec<i64>, m: i64) returns (result: i64)
  requires n >= 1
  requires n <= 1000
  requires |squares| == m
  requires m >= 1
  requires m <= 1000
  requires forall i: int :: 0 <= i && i < |squares| ==> 1 <= squares[i] && squares[i] <= n
  ensures correct_result(n, squares, result)
{
  var best: int := 0;
  ghost var wc: int := 0;
  var col: int := 1;
  while col <= n
    invariant 1 <= col <= n + 1
    invariant 0 <= best <= m
    invariant forall c: int :: 1 <= c < col ==> best <= count_occurrences(squares, c)
    invariant col > 1 ==> 1 <= wc < col && best == count_occurrences(squares, wc)
    decreases n + 1 - col
  {
    var k := count_of(squares, col);
    if col == 1 || k < best {
      best := k;
      wc := col;
    }
    col := col + 1;
  }
  assert 1 <= wc <= n;
  result := best;
}
