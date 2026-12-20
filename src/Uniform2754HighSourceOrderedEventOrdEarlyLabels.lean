import Uniform2754HighSourceOrderedEventOrdEarlyReceipt

/-! Names for the finite coordinates of the generated network.
Arm indices follow the signed offsets first, followed by root pairs. -/
namespace Uniform2754.EarlyReplay
open Digit

inductive Label where
  | flag (day pos : Nat)
  | node (arm : Nat) (path : List Bool)
  | carry (earlier : List (Nat × List Bool))
  | state (day index : Nat)

namespace Label

def ternary : Label → Bool
  | state _ _ => true
  | _ => false

def schedule (xs : List Label) : List (Nat × Bool) :=
  xs.zipIdx.map fun p => (p.2, p.1.ternary)

def agrees (xs : List Label) (a : Expr) : Bool :=
  (schedule xs).all (fun p => a.post.contains p) &&
    a.post.all (fun p => (schedule xs).contains p)

theorem mem_schedule {xs : List Label} {i : Nat} {t : Bool} :
    (i,t) ∈ schedule xs ↔ ∃ x, xs[i]? = some x ∧ x.ternary = t := by
  simp [schedule,List.mem_zipIdx_iff_getElem?]

theorem post_iff {xs : List Label} {a : Expr} (h : agrees xs a)
    (i : Nat) (t : Bool) :
    (i,t) ∈ a.post ↔ ∃ x, xs[i]? = some x ∧ x.ternary = t := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  exact (Iff.intro (h.2 (i,t)) (h.1 (i,t))).trans mem_schedule

#print axioms post_iff
end Label
end Uniform2754.EarlyReplay
