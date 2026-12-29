// intent: Given k people who each want to make n paper airplanes, where s airplanes can be made from one sheet of paper, and paper is sold in packs of p sheets each, find the minimum number of packs needed to buy so that each person has enough sheets to make their n airplanes.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0287 (apps apps_test_1381; MIT), solved by 7 of 9 models
//== preamble
ghost predicate ValidInput(k: int, n: int, s: int, p: int)
{
  k >= 1 && n >= 1 && s >= 1 && p >= 1 &&
  k <= 10000 && n <= 10000 && s <= 10000 && p <= 10000
}

ghost function SheetsPerPerson(n: int, s: int): int
  requires s >= 1
{
  (n + s - 1) / s
}

ghost function TotalSheetsNeeded(k: int, n: int, s: int): int
  requires s >= 1
{
  k * SheetsPerPerson(n, s)
}

ghost function MinPacksNeeded(k: int, n: int, s: int, p: int): int
  requires s >= 1 && p >= 1
{
  (TotalSheetsNeeded(k, n, s) + p - 1) / p
}

ghost predicate CorrectResult(result: int, k: int, n: int, s: int, p: int)
  requires s >= 1 && p >= 1
{
  result == MinPacksNeeded(k, n, s, p) &&
  result * p >= TotalSheetsNeeded(k, n, s) &&
  (result - 1) * p < TotalSheetsNeeded(k, n, s)
}
//== signature
method solve(k: int, n: int, s: int, p: int) returns (result: int)
  requires ValidInput(k, n, s, p)
  ensures result >= 1
  ensures CorrectResult(result, k, n, s, p)
//== solution
lemma CeilingDivisionProperty(a: int, b: int)
  requires a >= 0 && b >= 1
  ensures (a + b - 1) / b >= a / b
  ensures (a + b - 1) / b * b >= a
{
  // Dafny can verify this automatically
}

lemma MinPacksCorrectness(k: int, n: int, s: int, p: int)
  requires ValidInput(k, n, s, p)
  ensures MinPacksNeeded(k, n, s, p) >= 1
  ensures MinPacksNeeded(k, n, s, p) * p >= TotalSheetsNeeded(k, n, s)
  ensures (MinPacksNeeded(k, n, s, p) - 1) * p < TotalSheetsNeeded(k, n, s)
{
  var total := TotalSheetsNeeded(k, n, s);
  var result := MinPacksNeeded(k, n, s, p);
  
  // result >= 1
  assert k >= 1 && SheetsPerPerson(n, s) >= 1;
  assert total >= 1;
  assert result == (total + p - 1) / p;
  assert result >= total / p;
  assert total >= 1 && p >= 1;
  assert result >= 1;
  
  // result * p >= total
  CeilingDivisionProperty(total, p);
  
  // (result - 1) * p < total
  assert result == (total + p - 1) / p;
  // By definition of ceiling division
}

method solve(k: int, n: int, s: int, p: int) returns (result: int)
  requires ValidInput(k, n, s, p)
  ensures result >= 1
  ensures CorrectResult(result, k, n, s, p)

{
  var sheets_per_person := (n + s - 1) / s;
  var total_sheets := k * sheets_per_person;
  result := (total_sheets + p - 1) / p;
  
  MinPacksCorrectness(k, n, s, p);
}
