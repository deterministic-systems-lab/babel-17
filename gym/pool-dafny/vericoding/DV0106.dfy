//== preamble
//== signature
method is_even(n: i64) returns (result: bool)
  ensures result == (tmod(n, 2) == 0)
//== solution
method is_even(n: i64) returns (result: bool)
  ensures result == (tmod(n, 2) == 0)
{
  result := tmod(n, 2) == 0;
}
