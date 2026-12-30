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
method splay(t: tree, x: i64) returns (out: tree)
  requires t.node?
  requires is_bst(t)
  ensures out.node?
  ensures is_bst(out)
  ensures view(out) == view(t)
  ensures x in view(t) ==> out.val == x
  ensures !(x in view(t)) ==> out.val in view(out)
  decreases t
//== solution
method splay(t: tree, x: i64) returns (out: tree)
  requires t.node?
  requires is_bst(t)
  ensures out.node?
  ensures is_bst(out)
  ensures view(out) == view(t)
  ensures x in view(t) ==> out.val == x
  ensures !(x in view(t)) ==> out.val in view(out)
  decreases t
{
  match t
  case node(v, l, r) =>
    if x == v {
      out := t;
    } else if x < v {
      if l.leaf? {
        out := t;
      } else {
        var s := splay(l, x);
        match s
        case node(a, sl, sr) =>
          out := node(a, sl, node(v, sr, r));
      }
    } else {
      if r.leaf? {
        out := t;
      } else {
        var s2 := splay(r, x);
        match s2
        case node(b, sl2, sr2) =>
          out := node(b, node(v, l, sl2), sr2);
      }
    }
}
