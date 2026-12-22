import Uniform2754IncompleteD1SweepIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Forest SweepWord
namespace SweepIndex
variable {g d : ℤ} {b C : ℕ} {p : Spot → ℚ} (I : SweepIndex g b)

structure Lines (I : SweepIndex g b) (d : ℤ) (p : Spot → ℚ) (C : ℕ) where
  w : ℕ
  s : ℕ
  S : ℕ
  stride : C < s
  scale : 0 < S
  word : ℤ → ℤ → Bool → ℕ
  fee : Spot → ℕ
  price : ∀ z ∈ slotsHere g b, p z ≤ (fee z : ℚ)/S
  seed : ∀ l y, I.live d l y → g*size b ≤ y+d →
    1 ≤ _root_.Uniform2754.SideEval.Wide.digit w 0 (word l y false)
  line : ∀ i y, I.live d i y → ∀ need,
    match I.hit d i y with
    | none => word i y need = word (i+1) y need
    | some z =>
      let x := word (i+1) y need
      let v := word (y+d) ((arcs g b).right z) (need && decide (z.1+1 ≠ b))
      Room w s x (fee z) v ∧ word i y need = addMark w s x (fee z) v % 2^((C+1)*s*w)

theorem live.raise {I : SweepIndex g b} {l i y : ℤ} (h : I.live d l y)
    (lo : l ≤ i) (hi : i < y+d) : I.live d i y :=
  ⟨h.1,h.2.1,h.2.2.1.trans lo,h.2.2.2.1.trans lo,hi⟩

def Lines.words {I : SweepIndex g b} (T : Lines I d p C) (hd : 0 ≤ d) : WordTable g b d p C where
  w := T.w
  s := T.s
  S := T.S
  stride := T.stride
  scale := T.scale
  live := I.live d
  word := T.word
  fee := T.fee
  price := T.price
  pos := fun _ _ h => hd.trans h.2.2.1
  child := fun _ _ h _ hz => I.next h.1.le hz
  seed := T.seed
  skip := by
    intro l y live i lo hi no need
    have h := T.line i y (live.raise lo hi) need
    cases e : I.hit d i y with
    | none => rw [e] at h; exact h
    | some z =>
      obtain ⟨hz,eq⟩ := (I.hitIff (hd.trans live.2.2.1) lo hi z).mp e
      exact (no z hz eq).elim
  update := by
    intro l y live z hz need
    have mem := (mem_filter.mp hz).2
    let i := (arcs g b).left z - 1
    have lo : l ≤ i := by unfold i; omega
    have hi : i < y+d := by unfold i; omega
    have e : i+1 = (arcs g b).left z := sub_add_cancel _ _
    have hit := (I.hitIff (hd.trans live.2.2.1) lo hi z).mpr ⟨hz,e.symm⟩
    have h := T.line i y (live.raise lo hi) need
    rw [hit] at h
    dsimp only at h
    rw [e] at h
    exact h

#print axioms Lines.words
end SweepIndex
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
