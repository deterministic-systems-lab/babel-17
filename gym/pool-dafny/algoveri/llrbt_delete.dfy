//== preamble
datatype node = node(val: i64, is_red: bool, left: option<node>, right: option<node>)

ghost function view(n: node): set<int>
  decreases n
{
  ((match n.left { case none => {} case some(l) => view(l) })
   + (match n.right { case none => {} case some(r) => view(r) }))
  + {n.val as int}
}

ghost predicate is_bst(n: node)
  decreases n
{
  (match n.left {
     case none => true
     case some(l) => (forall x: int :: x in view(l) ==> x < n.val) && is_bst(l)
   })
  && (match n.right {
        case none => true
        case some(r) => (forall y: int :: y in view(r) ==> y > n.val) && is_bst(r)
      })
}

ghost function black_height(n: node): int
  decreases n
{
  if ((match n.left { case none => 1 case some(l1) => black_height(l1) }) != -1
      && (match n.right { case none => 1 case some(r1) => black_height(r1) }) != -1)
     && (match n.left { case none => 1 case some(l2) => black_height(l2) })
        == (match n.right { case none => 1 case some(r2) => black_height(r2) })
  then
    if !n.is_red
    then (match n.left { case none => 1 case some(l3) => black_height(l3) }) + 1
    else (match n.left { case none => 1 case some(l4) => black_height(l4) })
  else -1
}

ghost predicate satisfies_red_props(n: node)
  decreases n
{
  (((match n.left { case none => true case some(l) => satisfies_red_props(l) })
    && (match n.right { case none => true case some(r) => satisfies_red_props(r) }))
   && (match n.right { case none => true case some(r2) => !r2.is_red }))
  && (match n.left {
        case none => true
        case some(l2) =>
          if l2.is_red
          then (match l2.left { case none => true case some(ll) => !ll.is_red })
          else true
      })
}

ghost predicate is_llrbt(n: node)
{
  (is_bst(n) && black_height(n) != -1) && satisfies_red_props(n)
}

ghost predicate is_llrbt_opt(tree: option<node>)
{
  match tree
  case none => true
  case some(n) => is_llrbt(n)
}

ghost function view_opt(tree: option<node>): set<int>
{
  match tree
  case none => {}
  case some(n) => view(n)
}
//== signature
method delete(tree: option<node>, v: i64) returns (res: option<node>)
  requires is_llrbt_opt(tree)
  ensures view_opt(res) == view_opt(tree) - {v as int}
  ensures is_llrbt_opt(res)
//== solution
ghost predicate red_opt(o: option<node>)
{
  match o
  case none => false
  case some(q) => q.is_red
}

ghost predicate strict(n: node)
{
  !(n.is_red && red_opt(n.left))
}

ghost predicate strict_opt(o: option<node>)
{
  match o
  case none => true
  case some(q) => strict(q)
}

ghost function bh_opt(o: option<node>): int
{
  match o
  case none => 1
  case some(q) => black_height(q)
}

ghost predicate below(s: set<int>, b: int)
{
  forall z: int :: z in s ==> z < b
}

ghost predicate above(s: set<int>, b: int)
{
  forall z: int :: z in s ==> z > b
}

ghost predicate red_left_opt(o: option<node>)
{
  match o
  case none => false
  case some(q) => red_opt(q.left)
}

lemma bh_pos(n: node)
  ensures black_height(n) == -1 || black_height(n) >= 1
  decreases n
{
  match n.left {
    case none =>
    case some(l1) => bh_pos(l1);
  }
  match n.right {
    case none =>
    case some(r1) => bh_pos(r1);
  }
}

lemma vw(n: node)
  ensures view(n) == view_opt(n.left) + view_opt(n.right) + {n.val as int}
{
}

lemma parts(n: node)
  requires is_llrbt(n)
  ensures is_llrbt_opt(n.left)
  ensures is_llrbt_opt(n.right)
  ensures below(view_opt(n.left), n.val)
  ensures above(view_opt(n.right), n.val)
  ensures bh_opt(n.left) == bh_opt(n.right)
  ensures !red_opt(n.right)
  ensures red_opt(n.left) ==> !red_left_opt(n.left)
  ensures black_height(n) == bh_opt(n.left) + (if n.is_red then 0 else 1)
  ensures strict_opt(n.left)
  ensures strict_opt(n.right)
{
}

lemma join(n: node)
  requires is_llrbt_opt(n.left)
  requires is_llrbt_opt(n.right)
  requires below(view_opt(n.left), n.val)
  requires above(view_opt(n.right), n.val)
  requires bh_opt(n.left) == bh_opt(n.right)
  requires !red_opt(n.right)
  requires red_opt(n.left) ==> !red_left_opt(n.left)
  ensures is_llrbt(n)
  ensures black_height(n) == bh_opt(n.left) + (if n.is_red then 0 else 1)
{
  match n.left {
    case none =>
    case some(l1) => bh_pos(l1);
  }
}

method ins(t: option<node>, x: i64) returns (r: node)
  requires is_llrbt_opt(t)
  requires strict_opt(t)
  ensures view(r) == view_opt(t) + {x as int}
  ensures is_llrbt(r)
  ensures black_height(r) == bh_opt(t)
  ensures !red_opt(t) ==> strict(r)
  decreases t
{
  match t {
    case none =>
      r := node(x, true, none, none);
      vw(r);
      join(r);
    case some(h) =>
      vw(h);
      parts(h);
      var hv, hc, hl, hr := h.val, h.is_red, h.left, h.right;
      if x < hv {
        var l2 := ins(hl, x);
        vw(l2);
        parts(l2);
        var lv, lc, ll, lr := l2.val, l2.is_red, l2.left, l2.right;
        match ll {
          case none =>
            r := node(hv, hc, some(l2), hr);
            vw(r);
            join(r);
          case some(lln) =>
            vw(lln);
            parts(lln);
            var av, ac, al, ar := lln.val, lln.is_red, lln.left, lln.right;
            if lc && ac {
              assert below(view(l2), hv);
              assert lv in view(l2);
              assert lv < hv;
              assert above(view_opt(hr), lv);
              var a := node(av, false, al, ar);
              vw(a);
              join(a);
              var b := node(hv, false, lr, hr);
              vw(b);
              join(b);
              r := node(lv, true, some(a), some(b));
              vw(r);
              join(r);
            } else {
              r := node(hv, hc, some(l2), hr);
              vw(r);
              join(r);
            }
        }
      } else if x > hv {
        var r2 := ins(hr, x);
        vw(r2);
        parts(r2);
        var rv, rc, rl, rr := r2.val, r2.is_red, r2.left, r2.right;
        if rc {
          assert above(view(r2), hv);
          assert rv in view(r2);
          assert hv < rv;
          match hl {
            case none =>
              var a := node(hv, true, none, rl);
              vw(a);
              join(a);
              r := node(rv, hc, some(a), rr);
              vw(r);
              join(r);
            case some(ln) =>
              vw(ln);
              parts(ln);
              var bv, bc, bl, br := ln.val, ln.is_red, ln.left, ln.right;
              if bc {
                var a := node(bv, false, bl, br);
                vw(a);
                join(a);
                var b := node(rv, false, rl, rr);
                vw(b);
                join(b);
                r := node(hv, true, some(a), some(b));
                vw(r);
                join(r);
              } else {
                var a := node(hv, true, some(ln), rl);
                vw(a);
                join(a);
                r := node(rv, hc, some(a), rr);
                vw(r);
                join(r);
              }
          }
        } else {
          r := node(hv, hc, hl, some(r2));
          vw(r);
          join(r);
        }
      } else {
        r := h;
      }
  }
}

method insert(tree: option<node>, v: i64) returns (res: node)
  requires is_llrbt_opt(tree)
  ensures view(res) == view_opt(tree) + {v as int}
  ensures is_llrbt(res)
{
  match tree {
    case none =>
      res := ins(none, v);
    case some(h) =>
      // a black root is still a tree's root, and strict, as ins needs
      vw(h);
      parts(h);
      var b := node(h.val, false, h.left, h.right);
      vw(b);
      join(b);
      res := ins(some(b), v);
  }
}

method addall(src: option<node>, acc: option<node>) returns (out: option<node>)
  requires is_llrbt_opt(acc)
  ensures view_opt(out) == view_opt(acc) + view_opt(src)
  ensures is_llrbt_opt(out)
  decreases src
{
  match src {
    case none =>
      out := acc;
    case some(n) =>
      vw(n);
      var a1 := addall(n.left, acc);
      var a2 := addall(n.right, a1);
      var a3 := insert(a2, n.val);
      out := some(a3);
  }
}

method delete(tree: option<node>, v: i64) returns (res: option<node>)
  requires is_llrbt_opt(tree)
  ensures view_opt(res) == view_opt(tree) - {v as int}
  ensures is_llrbt_opt(res)
{
  match tree {
    case none =>
      res := none;
    case some(n) =>
      vw(n);
      parts(n);
      var dl := delete(n.left, v);
      var dr := delete(n.right, v);
      var m := addall(dr, dl);
      if n.val == v {
        res := m;
      } else {
        var r1 := insert(m, n.val);
        res := some(r1);
      }
  }
}
