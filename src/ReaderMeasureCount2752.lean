import ReaderMeasureMean2752
import ReaderMeasureJoint2752
import Uniform2752ReaderTags

/-! GridBounds.count on the very tags used for R4, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images Finset
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (lostMass)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Uniform2752.Reuse.Mask (avgKeys nu)
open Uniform2752.Reuse.Mask.LogRows (Calls failure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

theorem Space.count_rows (s : Space) (n : ℕ) (P : s.Exterior n → Prop) :
    (Fintype.card {ω : s.Rows n // P ω.1} : ℚ) =
      (∑ b : s.Leaf n, if P (s.exterior n b) then s.wt n b else 0) *
        Fintype.card (s.Rows n) := by
  have total := s.row_sum n (fun b => if P (s.exterior n b) then 1 else 0)
  have hit (ω : s.Rows n) (j : Column) := (s.location n ω j).1
  simp only [hit,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_boole] at total
  simp only [mul_ite,mul_one,mul_zero,← s.rows_card n,Nat.cast_mul] at total
  rw [Fintype.card_subtype]
  have hp : (Fintype.card Column : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  exact total.trans (by ac_rfl)

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)
    (coin : Draw) (tree : RawTable × Unit → coin.I → Block (D → Ans))
    {V : Type} (B : Book (start D coin tree) V) (n : ℕ)
    (c : Copies B.space)

def active (ω : B.space.Rows n) := usable (exteriorMask hb C coin tree B n ω.1)

variable (sel : (projected coin tree B n c).LiveLeaf (fun k => usable (failure hb C k)) → Draw)

abbrev tags := (projected coin tree B n c).tags (fun k => usable (failure hb C k)) sel

theorem discarded (h : LocalRows hb C coin tree B n c) :
    (Fintype.card {ω // ¬ active hb C coin tree B n ω} : ℚ) =
      lostMass (failure hb C) (tags hb C coin tree B n c sel) * Fintype.card (B.space.Rows n) := by
  refine (B.space.count_rows n (fun e => ¬ usable (exteriorMask hb C coin tree B n e))).trans ?_
  rw [lostMass,sum_filter]
  congr 1
  apply sum_congr rfl
  intro b _
  change _ = if ¬ usable (failure hb C ((projected coin tree B n c).key b))
    then B.space.wt n b else 0
  rw [common_usable hb C coin tree B n c h b]

theorem prepared :
    let T := tags hb C coin tree B n c sel
    T.Represents (avgKeys nu (Experiment.original D)) ∧
      (∀ k, T.live k → usable (failure hb C k)) ∧
      (∀ k, usable (failure hb C k) → 0 < T.mass k → T.live k) :=
  ⟨exchanged_rep D coin tree B.extension n c,fun _ on => on.1,fun _ on pos => ⟨on,pos⟩⟩

#print axioms Space.count_rows
#print axioms discarded
#print axioms prepared
end
end Uniform2752.Reader.Prep.Measure
