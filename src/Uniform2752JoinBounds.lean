import Uniform2752JoinPartner

/-! The RV64 displacements and unsigned COMPLETE comparisons for a join
draw. Only batch mode reads COMPLETE. A successful lazy request provides
the draw and all of the older partners. -/

namespace Uniform2752.JoinBounds
open Uniform2752.JoinPartner
set_option autoImplicit false

abbrev W := BitVec 64

def draws (nx ny a : Nat) := if a%2 = 0 then nx else ny
def others (nx ny a : Nat) := if a%2 = 0 then ny else nx
def count (a : Nat) := a/2 + a%2

def offset (step : W) := (step >>> (1 : Nat)) <<< (5 : Nat)
def current (step d : W) := d + offset step
def limit (step side p : W) := p + offset step + (side <<< (5 : Nat))

def long (step d ed : W) := !(current step d).ult ed

def clipped (batch : Bool) (step side d p ed ep : W) :=
  if batch && !long step d ed && !(limit step side p).ult ep then ep
  else limit step side p

structure Input (batch : Bool) (step side d p ed ep : W) (nx ny a : Nat) : Prop where
  index : step.toNat = a
  parity : side.toNat = a%2
  small : a < 2^32
  dsize : d.toNat + 32 * draws nx ny a ≤ 2^24
  psize : p.toNat + 32 * others nx ny a ≤ 2^24
  da : d.toNat % 8 = 0
  pa : p.toNat % 8 = 0
  lazyReady : batch = false → a/2 < draws nx ny a ∧ count a ≤ others nx ny a
  complete : batch = true →
    ed.toNat = d.toNat + 32 * draws nx ny a ∧ ep.toNat = p.toNat + 32 * others nx ny a

variable {batch : Bool} {step side d p ed ep : W} {nx ny a : Nat}

theorem width_eq :
    width nx ny a =
      if a/2 < draws nx ny a then min (count a) (others nx ny a) else 0 := by
  by_cases h : a%2 = 0
  · simp [width,draws,others,count,h]
  · simp [width,draws,others,count,show a%2 = 1 by omega]

theorem Input.draw (h : Input batch step side d p ed ep nx ny a) :
    (current step d).toNat = d.toNat + 32 * (a/2) := by
  have := h.dsize
  have := h.small
  simp only [current,offset,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,h.index]
  omega

theorem Input.stop (h : Input batch step side d p ed ep nx ny a) :
    (limit step side p).toNat = p.toNat + 32 * count a := by
  have := h.psize
  have := h.small
  simp only [limit,offset,BitVec.toNat_add,BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,h.index,h.parity,count]
  omega

theorem Input.absent (h : Input batch step side d p ed ep nx ny a) :
    (batch && long step d ed) = true ↔ draws nx ny a ≤ a/2 := by
  cases batch with
  | false =>
    simp [Nat.not_le.mpr (h.lazyReady rfl).1]
  | true =>
    simp [long,BitVec.ult,h.draw,(h.complete rfl).1]

theorem Input.clip (h : Input batch step side d p ed ep nx ny a)
    (ok : a/2 < draws nx ny a) :
    (clipped batch step side d p ed ep).toNat = p.toNat + 32 * width nx ny a := by
  rw [width_eq,if_pos ok]
  cases batch with
  | false =>
    rw [Nat.min_eq_left (h.lazyReady rfl).2]
    exact h.stop
  | true =>
    have l : long step d ed = false := by
      have := h.absent
      simp only [Bool.true_and] at this
      exact Bool.eq_false_iff.mpr (mt this.mp (Nat.not_le.mpr ok))
    have e := (h.complete rfl).2
    have f := h.stop
    simp only [clipped,l,Bool.not_false,Bool.true_and,BitVec.ult,Bool.not_eq_true',
      decide_eq_false_iff_not]
    split <;> omega

theorem Input.space (h : Input batch step side d p ed ep nx ny a)
    (ok : a/2 < draws nx ny a) {cursor : W} {k n : Nat}
    (start : cursor.toNat = p.toNat + 32*k) (suffix : k+n = width nx ny a) :
    ((current step d).toNat % 8 = 0 ∧ (current step d).toNat + 32 ≤ 2^24) ∧
    (cursor.toNat % 8 = 0 ∧ cursor.toNat + 32*n ≤ 2^24) ∧
    (clipped batch step side d p ed ep).toNat = cursor.toNat + 32*n := by
  rw [h.draw,h.clip ok]
  have := h.dsize
  have := h.psize
  have := h.da
  have := h.pa
  have bound : width nx ny a ≤ others nx ny a := by
    rw [width_eq,if_pos ok]
    exact Nat.min_le_right _ _
  omega

#print axioms Input.space
#print axioms Input.absent
#print axioms Input.clip
end Uniform2752.JoinBounds
