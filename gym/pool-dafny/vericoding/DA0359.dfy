//== preamble
ghost function pow(base: int, exp: int, modulus: int): int
  requires modulus > 0
  requires base >= 0
  requires exp >= 0
  decreases exp
{
  if exp == 0 then 1 else (base * pow(base, exp - 1, modulus)) % modulus
}

ghost function block_count_formula(n: int, i: int): int
  requires n >= 1 && (1 <= i && i <= n)
{
  if i == n then 10
  else (2 * 9 * pow(10, (n - i) - 1, 998244353) * 10
        + (if i < n - 1 then ((n - 1) - i) * 9 * 9 * pow(10, (n - i) - 2, 998244353) * 10 else 0)) % 998244353
}

ghost predicate valid_result(result: seq<int>, n: int)
  requires n >= 1
{
  (|result| == n && (forall k: int :: 0 <= k && k < n ==> 0 <= result[k] && result[k] < 998244353))
  && ((n >= 1 ==> result[n - 1] == 10)
      && (forall i: int :: 0 <= i && i < n - 1 ==> result[i] == block_count_formula(n, i + 1)))
}
//== signature
method solve(n: i64) returns (result: vec<i64>)
  requires n >= 1
  requires n <= 700
  ensures valid_result(result, n)
//== solution
method solve(n: i64) returns (result: vec<i64>)
  requires n >= 1
  requires n <= 700
  ensures valid_result(result, n)
{
  var pw: seq<int> := [1];
  while |pw| < n
    invariant 1 <= |pw| <= n
    invariant forall j: int :: 0 <= j < |pw| ==> pw[j] == pow(10, j, 998244353)
    decreases n - |pw|
  {
    assert pow(10, |pw|, 998244353) == (10 * pow(10, |pw| - 1, 998244353)) % 998244353;
    pw := pw + [(10 * pw[|pw| - 1]) % 998244353];
  }
  var r: seq<i64> := [];
  var l := 1;
  while l < n
    invariant 1 <= l <= n
    invariant |r| == l - 1
    invariant forall j: int :: 0 <= j < l - 1 ==> r[j] == block_count_formula(n, j + 1)
    invariant forall j: int :: 0 <= j < l - 1 ==> 0 <= r[j] < 998244353
    decreases n - l
  {
    var p1 := pw[(n - l) - 1];
    var p2 := if l < n - 1 then pw[(n - l) - 2] else 0;
    var v := (2 * 9 * p1 * 10 + (if l < n - 1 then ((n - 1) - l) * 9 * 9 * p2 * 10 else 0)) % 998244353;
    assert v == block_count_formula(n, l);
    r := r + [v];
    l := l + 1;
  }
  result := r + [10];
}
