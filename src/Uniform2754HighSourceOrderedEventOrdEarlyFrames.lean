import Uniform2754HighSourceOrderedEventOrdEarlySlots

/-! The node-table layout in residue coordinates. The reference
enumeration is computed without reading any of the generated prices. -/
namespace Uniform2754.EarlyReplay.Skeleton

structure Frame where
  arm : Nat
  path : List Bool
  date : Nat
  site : Nat

def tree (b : Bits) (i : Nat) : Nat → Nat → Nat → List Bool → List Frame
  | 0, _, _, _ => []
  | n+1, t, x, p =>
    if (paths b (n+1) t x).isEmpty then [] else
    ⟨i,p,t,x⟩ ::
      (tree b i n (t+1) (next b t x false) (p ++ [false]) ++
       tree b i n (t+1) (next b t x true) (p ++ [true]))

def forest (b : Bits) : Nat → List Seed → List Frame
  | _, [] => []
  | i, q::qs => tree b i q.depth q.date q.child [] ++ forest b (i+1) qs

def frames (b : Bits) := forest b 0 (initial b)

def nodeAt (xs : List Label) (i : Nat) (p : List Bool) : Option Nat → Bool
  | none => !(nodes xs).contains (i,p)
  | some j =>
    match xs[j]? with
    | some (.node k q) => i == k && p == q
    | _ => false

def flagAt (b : Bits) (xs : List Label) (t x : Nat) : Option Nat → Bool
  | none => !marked b t x
  | some j =>
    match xs[j]? with
    | some (.flag d y) => t == d && x == y
    | _ => false

def inScope (s : Table.Scope) : Option Nat → Bool
  | none => true
  | some j => s.contains (j,false)

def validScope (xs : List Label) (s : Table.Scope) :=
  s.all fun p => p.2 || (scheduleBit xs p.1)
where
  scheduleBit (xs : List Label) (i : Nat) :=
    match xs[i]? with
    | some (.state _ _) => false
    | _ => true

def linked (b : Bits) (xs : List Label) (f : Frame) (n : Gate.Node) : Bool :=
  validScope xs n.scope &&
  inScope n.scope (some n.used) && inScope n.scope n.left &&
  inScope n.scope n.right && inScope n.scope n.flag &&
  nodeAt xs f.arm f.path (some n.used) &&
  nodeAt xs f.arm (f.path ++ [false]) n.left &&
  nodeAt xs f.arm (f.path ++ [true]) n.right &&
  (if n.terminal then n.flag.isNone else flagAt b xs f.date f.site n.flag)

def paired (b : Bits) (xs : List Label) : List Frame → List (Gate.Node × Nat) → Bool
  | [], [] => true
  | f::fs, n::ns => linked b xs f n.1 && paired b xs fs ns
  | _, _ => false

def layout (b : Bits) (xs : List Label) (r : Receipt) := paired b xs (frames b) r.nodes

end Uniform2754.EarlyReplay.Skeleton
