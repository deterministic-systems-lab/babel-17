//== preamble
datatype tree = leaf | node(val: i64, left: tree, right: tree)

ghost function view(t: tree): set<int>
  decreases t
{
  match t
  case leaf => {}
  case node(v, l, r) => view(l) + view(r) + {v as int}
}

ghost predicate is_bst(t: tree)
  decreases t
{
  match t
  case leaf => true
  case node(v, l, r) =>
    (is_bst(l) && is_bst(r))
    && ((forall x: int :: x in view(l) ==> x < v) && (forall x: int :: x in view(r) ==> x > v))
}
//== signature
method delete(t: tree, x: i64) returns (out: tree)
  requires x >= 0
  requires is_bst(t)
  ensures is_bst(out)
  ensures view(out) == view(t) - {x as int}
//== solution
method join(l: tree, r: tree, p: i64) returns (out: tree)
  requires is_bst(l)
  requires is_bst(r)
  requires forall y: int :: y in view(l) ==> y < p
  requires forall y: int :: y in view(r) ==> y > p
  ensures is_bst(out)
  ensures view(out) == view(l) + view(r)
  decreases l
{
  match l {
    case leaf =>
      out := r;
    case node(a, ll, lr) =>
      assert view(l) == view(ll) + view(lr) + {a as int};
      var j := join(lr, r, p);
      assert a in view(l);
      out := node(a, ll, j);
  }
}

method delete(t: tree, x: i64) returns (out: tree)
  requires x >= 0
  requires is_bst(t)
  ensures is_bst(out)
  ensures view(out) == view(t) - {x as int}
{
  match t {
    case leaf =>
      out := leaf;
    case node(v, l, r) =>
      if x < v {
        var l2 := delete(l, x);
        out := node(v, l2, r);
      } else if x > v {
        var r2 := delete(r, x);
        out := node(v, l, r2);
      } else {
        out := join(l, r, v);
      }
  }
}
