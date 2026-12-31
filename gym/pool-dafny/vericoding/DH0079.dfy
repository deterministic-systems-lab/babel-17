//== preamble
ghost function cube(n: int): int
{
  n * n * n
}
//== signature
method is_cube(n: i64) returns (r: bool)
  requires n >= 0
  requires n <= 1000000
  ensures r ==> exists k: int :: (0 <= k && k <= n) && n == cube(k)
  ensures !r ==> forall k: int :: (0 <= k && k <= n) ==> n != cube(k)
//== solution
lemma cube_mono(i: int, k: int)
  requires 0 <= i
  requires i <= k
  ensures cube(i) <= cube(k)
{
  assert i * i <= i * k;
  assert i * k <= k * k;
  assert i * i * i <= k * k * i;
  assert k * k * i <= k * k * k;
}

lemma cube_ge(i: int)
  requires 0 <= i
  ensures i <= i * i * i
{
  if i > 0 {
    assert i * i >= i;
    assert i * i * i >= i * i;
  }
}

method is_cube(n: i64) returns (r: bool)
  requires n >= 0
  requires n <= 1000000
  ensures r ==> exists k: int :: (0 <= k && k <= n) && n == cube(k)
  ensures !r ==> forall k: int :: (0 <= k && k <= n) ==> n != cube(k)
{
  var i := 0;
  while i * i * i < n
    invariant 0 <= i <= n
    invariant forall j: int :: 0 <= j < i ==> cube(j) < n
    decreases n - i
  {
    cube_ge(i);
    i := i + 1;
  }
  assert cube(i) == i * i * i;
  forall k: int | i <= k
    ensures cube(i) <= cube(k)
  {
    cube_mono(i, k);
  }
  r := i * i * i == n;
}
