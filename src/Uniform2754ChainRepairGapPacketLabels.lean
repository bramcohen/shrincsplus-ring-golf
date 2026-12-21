import Uniform2754ChainRepairGapPacketRelated

/-! A second interpretation of the tape. A label (r,u) certifies coverage
of the transitions leaving endpoint r whose left rank is at least u.
The first h ranks separate the h tiles clipped to the left boundary. -/
namespace Uniform2754.Packet
open Tape

structure Grid where
  h : Nat
  gap : Nat
  stop : Nat

namespace Grid
abbrev Mark := Option (Nat × Nat)

def half (a : Grid) (j : Nat) := 2^(a.h-j-1)

def valid (a : Grid) (u j : Nat) : Bool :=
  if u < a.h then j == u else
  let x := u-a.h+1
  if j < a.h then x % (2*a.half j) == a.half j
  else x % 2^a.h == 0

def right (a : Grid) (u j : Nat) :=
  min a.stop (if u < a.h then a.half j else u-a.h+1+2*a.half j)

def high (a : Grid) (r : Nat) := a.h+r+a.gap

def covers (a : Grid) (r b : Nat) : Mark → Bool
  | none => false
  | some (s,v) => s == b && decide (v ≤ a.high r)

def move (a : Grid) (r u j : Nat) (child : Mark) :=
  a.valid u j && (decide (a.h ≤ j) || decide (a.right u j ≤ r) ||
    a.covers r (a.right u j) child)

def lower (a : Grid) : Mark → Mark → Nat → Mark
  | some (r,u+1), child, j => if a.move r u j child then some (r,u) else none
  | _, _, _ => none

def labels (a : Grid) : Ops Mark where
  zero := none
  one := some (a.stop,0)
  step := a.lower

def initial (a : Grid) : List Mark :=
  (List.range a.stop).map fun r => some (r,a.high r)

variable {α : Type} (P : Nat → Nat → α → Prop)

def Holds : Mark → α → Prop
  | none, _ => True
  | some (r,u), x => P r u x

variable {a : Grid} {o : Ops α}

structure Rules (a : Grid) (o : Ops α) : Prop where
  start : ∀ r < a.stop, P r (a.high r) o.zero
  last : P a.stop 0 o.one
  step : ∀ {r u j x y b}, P r (u+1) x → Holds P b y → a.move r u j b = true →
    P r u (o.step x y j)

variable {P}

theorem Rules.preserves (h : Rules P a o) : Preserves (Holds P) a.labels o where
  zero := True.intro
  one := h.last
  step := by
    intro m x n y hx hy j
    change Holds P (a.lower m n j) _
    cases m with
    | none => exact True.intro
    | some z =>
      obtain ⟨r,u⟩ := z
      cases u with
      | zero => exact True.intro
      | succ u =>
        rw [lower]
        split
        · exact h.step hx hy (by assumption)
        · exact True.intro

theorem Rules.seed (h : Rules P a o) :
    Aligned (Holds P) a.initial (List.replicate a.stop o.zero) := by
  have aux (rs : List Nat) (hr : ∀ r ∈ rs, r < a.stop) :
      Aligned (Holds P) (rs.map fun r => some (r,a.high r)) (List.replicate rs.length o.zero) := by
    induction rs with
    | nil => exact .nil
    | cons r rs ih =>
      rw [List.length_cons,List.replicate_succ]
      exact .cons (h.start r (hr r (by simp))) (ih (fun x hx => hr x (by simp [hx])))
  simpa only [initial,List.length_range] using aux (List.range a.stop) (fun _ e => List.mem_range.mp e)

theorem Rules.pass (h : Rules P a o) {xs ys : List Mark} {ps : List α}
    (c : Cut) (prev : Aligned (Holds P) xs ps)
    (ok : (run a.labels c xs == ys) = true) :
    Aligned (Holds P) ys (run o c ps) := by
  rw [← eq_of_beq ok]
  exact h.preserves.execute c prev

#print axioms Rules.pass
end Grid
end Uniform2754.Packet
