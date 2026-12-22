import Uniform2754IncompleteD1SweepTable
import Uniform2754IncompleteD1SweepCut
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

structure WordTable (g : ℤ) (b : ℕ) (d : ℤ) (p : Spot → ℚ) (C : ℕ) where
  w : ℕ
  s : ℕ
  S : ℕ
  stride : C < s
  scale : 0 < S
  live : ℤ → ℤ → Prop
  word : ℤ → ℤ → Bool → ℕ
  fee : Spot → ℕ
  price : ∀ z ∈ slotsHere g b, p z ≤ (fee z : ℚ)/S
  pos : ∀ l y, live l y → 0 ≤ l
  child : ∀ l y, live l y → ∀ z ∈ moves g b d l y, live (y+d) ((arcs g b).right z)
  seed : ∀ l y, live l y → g*size b ≤ y+d →
    1 ≤ _root_.Uniform2754.SideEval.Wide.digit w 0 (word l y false)
  skip : ∀ l y, live l y → ∀ i, l ≤ i → i < y+d →
    (∀ z ∈ moves g b d l y, (arcs g b).left z ≠ i+1) →
    ∀ need, word i y need = word (i+1) y need
  update : ∀ l y, live l y → ∀ z ∈ moves g b d l y, ∀ need,
    let i := (arcs g b).left z
    let x := word i y need
    let v := word (y+d) ((arcs g b).right z) (need && decide (z.1+1 ≠ b))
    Room w s x (fee z) v ∧ word (i-1) y need = addMark w s x (fee z) v % 2^((C+1)*s*w)

def WordTable.table {g d : ℤ} {b : ℕ} {p : Spot → ℚ} {C : ℕ} (T : WordTable g b d p C) :
    SweepTable g b d p C where
  live := T.live
  value := fun c l y need r => SweepWord.read T.w T.s T.S (T.word l y need) c r
  pos := T.pos
  child := T.child
  base := by
    intro l y live need r
    rw [Forest.replay]
    split
    · rename_i h
      rw [h.2.1,h.2.2]
      simpa only [SweepWord.read,le_refl,if_true,zero_mul,zero_add,pow_zero,div_one,Nat.cast_one]
        using (Nat.cast_le (α:=ℚ)).mpr (T.seed l y live h.1)
    · exact readNN _ _ _ _ _ _
  nn := fun _ _ _ _ _ _ => readNN _ _ _ _ _ _
  down := by
    intro c hc l y live need r i lo hi
    by_cases ex : ∃ z ∈ moves g b d l y, (arcs g b).left z = i+1
    · obtain ⟨z,hz,e⟩ := ex
      obtain ⟨h,eq⟩ := T.update l y live z hz need
      rw [e,add_sub_cancel_right] at eq
      rw [e] at h
      rw [eq,cutRead T.stride hc]
      exact readStep h _ _ _
    · push Not at ex
      rw [T.skip l y live i lo hi ex need]
  pay := by
    intro c hc l y live need r z hz
    obtain ⟨h,eq⟩ := T.update l y live z hz need
    rw [eq,cutRead T.stride hc]
    exact SweepWord.paid h T.scale (T.price z (mem_filter.mp hz).1) c r

#print axioms WordTable.table
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
