//== preamble
ghost predicate valid_input(cards: seq<int>)
{
  (|cards| >= 1 && (forall i: int :: 0 <= i && i < |cards| ==> cards[i] > 0))
  && (forall i: int, j: int :: (0 <= i && i < j) && j < |cards| ==> cards[i] != cards[j])
}

ghost function sum(cards: seq<int>): int
  decreases |cards|
{
  if |cards| == 0 then 0 else cards[0] + sum(cards[1..])
}

ghost function sereja_optimal_score(cards: seq<int>, left: int, right: int, sereja_turn: bool): int
  requires (0 <= left && left <= right) && right < |cards|
  decreases (right - left) + 1
{
  if left == right then
    (if sereja_turn then cards[left] else 0)
  else if cards[left] > cards[right] then
    (if sereja_turn then cards[left] else 0) + sereja_optimal_score(cards, left + 1, right, !sereja_turn)
  else
    (if sereja_turn then cards[right] else 0) + sereja_optimal_score(cards, left, right - 1, !sereja_turn)
}

ghost predicate valid_output(scores: seq<int>, cards: seq<int>)
  requires valid_input(cards)
{
  ((((|scores| == 2 && scores[0] >= 0) && scores[1] >= 0)
    && scores[0] + scores[1] == sum(cards))
   && scores[0] == sereja_optimal_score(cards, 0, |cards| - 1, true))
  && scores[1] == sum(cards) - sereja_optimal_score(cards, 0, |cards| - 1, true)
}
//== signature
method solve(cards: vec<i64>) returns (scores: vec<i64>)
  requires valid_input(cards)
  requires forall i: int :: 0 <= i && i < |cards| ==> in_i64(sum(cards[i..]))
  ensures valid_output(scores, cards)
//== solution
ghost function rsum(cards: seq<int>, l: int, r: int): int
  requires (0 <= l && l <= r + 1) && r < |cards|
  decreases (r + 1) - l
{
  if l > r then 0 else cards[l] + rsum(cards, l + 1, r)
}

lemma rsum_right(cards: seq<int>, l: int, r: int)
  requires (0 <= l && l <= r) && r < |cards|
  ensures rsum(cards, l, r) == rsum(cards, l, r - 1) + cards[r]
  decreases r - l
{
  if l < r {
    rsum_right(cards, l + 1, r);
  }
}

lemma sum_drop(cards: seq<int>, l: int)
  requires 0 <= l <= |cards|
  ensures sum(cards[l..]) == rsum(cards, l, |cards| - 1)
  decreases |cards| - l
{
  if l < |cards| {
    assert cards[l..][1..] == cards[l + 1..];
    sum_drop(cards, l + 1);
  }
}

method solve(cards: vec<i64>) returns (scores: vec<i64>)
  requires valid_input(cards)
  requires forall i: int :: 0 <= i && i < |cards| ==> in_i64(sum(cards[i..]))
  ensures valid_output(scores, cards)
{
  var n := |cards|;
  var total := 0;
  var i := n;
  while i > 0
    invariant 0 <= i <= n
    invariant total == sum(cards[i..])
    decreases i
  {
    assert cards[i - 1..][1..] == cards[i..];
    total := cards[i - 1] + total;
    i := i - 1;
  }
  assert cards[0..] == cards;
  sum_drop(cards, 0);
  assert in_i64(sum(cards[0..]));
  ghost var goal := sereja_optimal_score(cards, 0, n - 1, true);
  var l, r, turn, s0 := 0, n - 1, true, 0;
  while l < r
    invariant (0 <= l <= r) && r < n
    invariant s0 + sereja_optimal_score(cards, l, r, turn) == goal
    invariant 0 <= s0 && s0 + rsum(cards, l, r) <= total
    decreases r - l
  {
    if cards[l] > cards[r] {
      if turn {
        s0 := s0 + cards[l];
      }
      l := l + 1;
    } else {
      rsum_right(cards, l, r);
      if turn {
        s0 := s0 + cards[r];
      }
      r := r - 1;
    }
    turn := !turn;
  }
  assert rsum(cards, l, l) == cards[l] + rsum(cards, l + 1, l);
  if turn {
    s0 := s0 + cards[l];
  }
  scores := [s0, total - s0];
}
