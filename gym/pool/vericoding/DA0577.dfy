// intent: Given n objects with sizes and m boxes of capacity k, find the maximum number of objects that can be packed using a greedy algorithm by potentially removing leftmost objects. The greedy algorithm processes objects from left to right, placing each object in the current box if it fits, otherwise using a new empty box.
// difficulty: vericoding
// source: vericoding 387cd6999679 DA0577 (apps apps_test_4430; MIT), solved by 6 of 9 models
//== preamble
ghost function GreedyPackFromEnd(a: seq<int>, boxes: int, capacity: int): int
    requires boxes >= 1
    requires capacity >= 1
    requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= capacity
{
    GreedyPackFromEndHelper(a, |a| - 1, boxes, capacity, capacity)
}

ghost function GreedyPackFromEndHelper(a: seq<int>, pos: int, boxes_left: int, capacity: int, current_box_space: int): int
    requires capacity >= 1
    requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= capacity
    requires boxes_left >= 1
    requires 0 <= current_box_space <= capacity
    decreases pos + 1
{
    if pos < 0 then 0
    else if pos >= |a| then 0
    else if a[pos] > capacity then 0
    else if a[pos] <= current_box_space then
        1 + GreedyPackFromEndHelper(a, pos - 1, boxes_left, capacity, current_box_space - a[pos])
    else if boxes_left > 1 then
        1 + GreedyPackFromEndHelper(a, pos - 1, boxes_left - 1, capacity, capacity - a[pos])
    else
        0
}
//== signature
method solve(n: int, m: int, k: int, a: seq<int>) returns (result: int)
    requires n >= 0
    requires m >= 1
    requires k >= 1
    requires |a| == n
    requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= k
    ensures 0 <= result <= n
    ensures result == GreedyPackFromEnd(a, m, k)
//== solution
lemma GreedyPackFromEndHelperBound(a: seq<int>, pos: int, boxes_left: int, capacity: int, current_box_space: int)
  requires capacity >= 1
  requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= capacity
  requires boxes_left >= 1
  requires 0 <= current_box_space <= capacity
  requires -1 <= pos < |a|
  ensures 0 <= GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) <= pos + 1
  decreases pos + 1
{
  if pos < 0 {
    // GreedyPackFromEndHelper returns 0 when pos < 0
    assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) == 0;
  } else {
    // pos >= 0
    if a[pos] > capacity {
      // per function body, returns 0 in this case
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) == 0;
    } else if a[pos] <= current_box_space {
      // a[pos] fits into current box
      // use induction on pos-1
      GreedyPackFromEndHelperBound(a, pos - 1, boxes_left, capacity, current_box_space - a[pos]);
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) ==
             1 + GreedyPackFromEndHelper(a, pos - 1, boxes_left, capacity, current_box_space - a[pos]);
      assert 0 <= GreedyPackFromEndHelper(a, pos - 1, boxes_left, capacity, current_box_space - a[pos]);
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) <= 1 + (pos - 1 + 1);
    } else if boxes_left > 1 {
      // need a new box
      GreedyPackFromEndHelperBound(a, pos - 1, boxes_left - 1, capacity, capacity - a[pos]);
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) ==
             1 + GreedyPackFromEndHelper(a, pos - 1, boxes_left - 1, capacity, capacity - a[pos]);
      assert GreedyPackFromEndHelper(a, pos - 1, boxes_left - 1, capacity, capacity - a[pos]) >= 0;
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) <= 1 + (pos - 1 + 1);
    } else {
      // no boxes left to open, returns 0
      assert GreedyPackFromEndHelper(a, pos, boxes_left, capacity, current_box_space) == 0;
    }
  }
}

lemma GreedyPackFromEndBound(a: seq<int>, boxes: int, capacity: int)
  requires boxes >= 1
  requires capacity >= 1
  requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= capacity
  ensures 0 <= GreedyPackFromEnd(a, boxes, capacity) <= |a|
{
  // GreedyPackFromEnd delegates to helper at pos = |a| - 1 with current_box_space = capacity
  if |a| == 0 {
    assert GreedyPackFromEnd(a, boxes, capacity) == GreedyPackFromEndHelper(a, -1, boxes, capacity, capacity);
    assert GreedyPackFromEndHelper(a, -1, boxes, capacity, capacity) == 0;
  } else {
    GreedyPackFromEndHelperBound(a, |a| - 1, boxes, capacity, capacity);
  }
}

method solve(n: int, m: int, k: int, a: seq<int>) returns (result: int)
    requires n >= 0
    requires m >= 1
    requires k >= 1
    requires |a| == n
    requires forall i :: 0 <= i < |a| ==> 1 <= a[i] <= k
    ensures 0 <= result <= n
    ensures result == GreedyPackFromEnd(a, m, k)

{
  result := GreedyPackFromEnd(a, m, k);
  GreedyPackFromEndBound(a, m, k);
}
