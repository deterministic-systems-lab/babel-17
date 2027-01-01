//== preamble
//== signature
method is_nested(s: vec<i64>) returns (res: bool)
  ensures res == (exists x: int, y: int, z: int, w: int :: (((0 <= x && x < y) && (y < z && z < w)) && w < |s|) && ((s[x] == 0 && s[y] == 0) && (s[z] == 1 && s[w] == 1)))
//== solution
method is_nested(s: vec<i64>) returns (res: bool)
  ensures res == (exists x: int, y: int, z: int, w: int :: (((0 <= x && x < y) && (y < z && z < w)) && w < |s|) && ((s[x] == 0 && s[y] == 0) && (s[z] == 1 && s[w] == 1)))
{
  // st counts the pattern's brackets found so far, each the first after the one before:
  // a the first 0, b the first 0 after a, c the first 1 after b
  var n := |s|;
  var st := 0;
  var a, b, c := 0, 0, 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant 0 <= st <= 3
    invariant st == 0 ==> forall j: int :: 0 <= j < i ==> s[j] != 0
    invariant st >= 1 ==> 0 <= a < i && s[a] == 0
    invariant st >= 1 ==> forall j: int :: 0 <= j < a ==> s[j] != 0
    invariant st == 1 ==> forall j: int :: a < j < i ==> s[j] != 0
    invariant st >= 2 ==> a < b < i && s[b] == 0
    invariant st >= 2 ==> forall j: int :: a < j < b ==> s[j] != 0
    invariant st == 2 ==> forall j: int :: b < j < i ==> s[j] != 1
    invariant st >= 3 ==> b < c < i && s[c] == 1
    invariant st >= 3 ==> forall j: int :: b < j < c ==> s[j] != 1
    invariant st == 3 ==> forall j: int :: c < j < i ==> s[j] != 1
    decreases n - i
  {
    var v := s[i];
    if st == 0 {
      if v == 0 {
        a, st := i, 1;
      }
    } else if st == 1 {
      if v == 0 {
        b, st := i, 2;
      }
    } else if st == 2 {
      if v == 1 {
        c, st := i, 3;
      }
    } else if v == 1 {
      assert (((0 <= a && a < b) && (b < c && c < i)) && i < |s|) && ((s[a] == 0 && s[b] == 0) && (s[c] == 1 && s[i] == 1));
      return true;
    }
    i := i + 1;
  }
  forall x: int, y: int, z: int, w: int | (((0 <= x && x < y) && (y < z && z < w)) && w < |s|)
    ensures !((s[x] == 0 && s[y] == 0) && (s[z] == 1 && s[w] == 1))
  {
    if (s[x] == 0 && s[y] == 0) && (s[z] == 1 && s[w] == 1) {
      // the first 0 is at or before x, the next 0 at or before y, the next 1 at or before z
      assert st >= 1 && a <= x;
      assert st >= 2 && b <= y;
      assert st >= 3 && c <= z;
      assert false;
    }
  }
  return false;
}
