//== preamble
ghost predicate is_ugly_helper(n: int)
  requires n > 0
  decreases n
{
  if n == 1 then true
  else if n % 2 == 0 then is_ugly_helper(n / 2)
  else if n % 3 == 0 then is_ugly_helper(n / 3)
  else if n % 5 == 0 then is_ugly_helper(n / 5)
  else false
}

ghost predicate is_ugly(n: int)
{
  n > 0 && is_ugly_helper(n)
}

ghost function ugly_below(m: int): int
  requires m >= 0
  decreases m
{
  if m == 0 then 0 else ugly_below(m - 1) + (if is_ugly(m - 1) then 1 else 0)
}
//== signature
method nth_ugly_number(n: i64) returns (result: i64)
  requires n > 0
  requires n <= 63
  ensures result > 0
  ensures is_ugly(result)
  ensures ugly_below(result) == n - 1
//== solution
// the port's second spec, a helper here
method check_ugly(m: i64) returns (r: bool)
  requires m > 0
  ensures r == is_ugly(m)
{
  var x := m;
  while x != 1
    invariant x >= 1
    invariant is_ugly_helper(x) == is_ugly_helper(m)
    decreases x
  {
    if x % 2 == 0 {
      x := x / 2;
    } else if x % 3 == 0 {
      x := x / 3;
    } else if x % 5 == 0 {
      x := x / 5;
    } else {
      return false;
    }
  }
  return true;
}

ghost function pow2(e: int): int
  requires e >= 0
  decreases e
{
  if e == 0 then 1 else 2 * pow2(e - 1)
}

lemma pow2_ugly(e: int)
  requires e >= 0
  ensures pow2(e) >= 1
  ensures is_ugly(pow2(e))
  decreases e
{
  if e > 0 {
    pow2_ugly(e - 1);
    assert pow2(e) == 2 * pow2(e - 1);
    assert pow2(e) / 2 == pow2(e - 1);
    assert pow2(e) % 2 == 0;
  }
}

lemma pow2_mono(a: int, b: int)
  requires 0 <= a <= b
  ensures pow2(a) <= pow2(b)
  decreases b
{
  if a < b {
    pow2_mono(a, b - 1);
    pow2_ugly(b - 1);
  }
}

lemma pow2_62()
  ensures pow2(62) == 4611686018427387904
{
  assert pow2(8) == 256;
  assert pow2(16) == 65536;
  assert pow2(24) == 16777216;
  assert pow2(32) == 4294967296;
  assert pow2(40) == 1099511627776;
  assert pow2(48) == 281474976710656;
  assert pow2(56) == 72057594037927936;
}

method nth_ugly_number(n: i64) returns (result: i64)
  requires n > 0
  requires n <= 63
  ensures result > 0
  ensures is_ugly(result)
  ensures ugly_below(result) == n - 1
{
  pow2_62();
  pow2_ugly(n - 1);
  pow2_mono(n - 1, 62);
  var m: int := 1;
  var count := 0;
  ghost var e := 0;
  while true
    invariant 0 <= count < n
    invariant m >= 1
    invariant count == ugly_below(m)
    invariant 0 <= e <= count
    invariant m <= pow2(e)
    invariant pow2(e) < 2 * m
    invariant m <= pow2(n - 1)
    decreases pow2(n - 1) - m
  {
    pow2_mono(e, n - 1);
    pow2_ugly(e);
    var u := check_ugly(m);
    if u {
      if count + 1 == n {
        return m;
      }
      count := count + 1;
    }
    e := if m == pow2(e) then e + 1 else e;
    m := m + 1;
    pow2_mono(e, n - 1);
  }
}
