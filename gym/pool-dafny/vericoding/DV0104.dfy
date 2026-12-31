//== preamble
ghost predicate is_even(n: int)
{
  tmod(n, 2) == 0
}

ghost predicate is_odd(n: int)
{
  tmod(n, 2) != 0
}
//== signature
method first_even_odd_difference(a: vec<i64>) returns (result: i64)
  requires |a| > 1
  requires exists x: int :: (0 <= x < |a|) && is_even(a[x])
  requires exists x: int :: (0 <= x < |a|) && is_odd(a[x])
  requires forall i: int, j: int :: ((0 <= i < |a|) && (0 <= j < |a|)) && ((is_even(a[i]) && is_odd(a[j])) && ((forall k: int :: 0 <= k < i ==> is_odd(a[k])) && (forall k: int :: 0 <= k < j ==> is_even(a[k])))) ==> in_i64(a[i] - a[j])
  ensures exists i: int, j: int :: ((0 <= i < |a|) && (0 <= j < |a|)) && ((is_even(a[i]) && is_odd(a[j])) && ((result == a[i] - a[j]) && ((forall k: int :: 0 <= k < i ==> is_odd(a[k])) && (forall k: int :: 0 <= k < j ==> is_even(a[k])))))
//== solution
method first_even_odd_difference(a: vec<i64>) returns (result: i64)
  requires |a| > 1
  requires exists x: int :: (0 <= x < |a|) && is_even(a[x])
  requires exists x: int :: (0 <= x < |a|) && is_odd(a[x])
  requires forall i: int, j: int :: ((0 <= i < |a|) && (0 <= j < |a|)) && ((is_even(a[i]) && is_odd(a[j])) && ((forall k: int :: 0 <= k < i ==> is_odd(a[k])) && (forall k: int :: 0 <= k < j ==> is_even(a[k])))) ==> in_i64(a[i] - a[j])
  ensures exists i: int, j: int :: ((0 <= i < |a|) && (0 <= j < |a|)) && ((is_even(a[i]) && is_odd(a[j])) && ((result == a[i] - a[j]) && ((forall k: int :: 0 <= k < i ==> is_odd(a[k])) && (forall k: int :: 0 <= k < j ==> is_even(a[k])))))
{
  var n := |a|;
  var fe := -1;
  var fo := -1;
  var i := 0;
  while i < n && (fe == -1 || fo == -1)
    invariant 0 <= i <= n
    invariant fe == -1 || (0 <= fe < i && is_even(a[fe]))
    invariant fo == -1 || (0 <= fo < i && is_odd(a[fo]))
    invariant fe == -1 ==> forall k: int :: 0 <= k < i ==> is_odd(a[k])
    invariant fo == -1 ==> forall k: int :: 0 <= k < i ==> is_even(a[k])
    invariant fe != -1 ==> forall k: int :: 0 <= k < fe ==> is_odd(a[k])
    invariant fo != -1 ==> forall k: int :: 0 <= k < fo ==> is_even(a[k])
    decreases n - i
  {
    if fe == -1 && tmod(a[i], 2) == 0 {
      fe := i;
    }
    if fo == -1 && tmod(a[i], 2) != 0 {
      fo := i;
    }
    i := i + 1;
  }
  assert fe != -1 && fo != -1;
  assert in_i64(a[fe] - a[fo]);
  result := a[fe] - a[fo];
}
