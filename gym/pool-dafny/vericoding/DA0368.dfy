//== preamble
ghost function count_face_down_cards(n: int, m: int): int
  requires n >= 1 && m >= 1
{
  if n == 1 && m == 1 then 1
  else if n == 1 then m - 2
  else if m == 1 then n - 2
  else (n - 2) * (m - 2)
}
//== signature
method solve(n: i64, m: i64) returns (result: i64)
  requires n >= 1
  requires m >= 1
  requires in_i64((n - 2) * (m - 2))
  ensures result == count_face_down_cards(n, m)
  ensures result >= 0
//== solution
lemma product_nonneg(x: int, y: int)
  requires x >= 0 && y >= 0
  ensures x * y >= 0
{
}

method solve(n: i64, m: i64) returns (result: i64)
  requires n >= 1
  requires m >= 1
  requires in_i64((n - 2) * (m - 2))
  ensures result == count_face_down_cards(n, m)
  ensures result >= 0
{
  if n == 1 && m == 1 {
    result := 1;
  } else if n == 1 {
    result := m - 2;
  } else if m == 1 {
    result := n - 2;
  } else {
    product_nonneg(n - 2, m - 2);
    result := (n - 2) * (m - 2);
  }
}
