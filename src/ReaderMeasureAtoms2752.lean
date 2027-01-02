import ReaderMeasurePhysical2752
import SignLogInstalledGridPool2752

/-! Exact observed-table masses on the actual measured book. -/
namespace Uniform2752.Reader.Prep.Measure

open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.Coupled (Cells fillFree)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (prodMean ignoreMean)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {D N : Finset Query}

abbrev Observed (D N : Finset Query) := {c : Cells N // c.val ∈ D}
private abbrev Unobserved (D N : Finset Query) := {c : Cells N // c.val ∉ D}

def outsideAgrees (N : Finset Query) (o : Query → Ans) (y : D → Ans) : Prop :=
  ∀ d : D, d.val ∉ N → o d.val = y d

private def freeAgrees (w : Words N) (y : D → Ans) : Prop :=
  ∀ c : Observed D N, w c.val = y ⟨c.val.val, c.property⟩

private def mergeWords (v : Observed D N → Ans) (u : Unobserved D N → Ans) :
    Words N := fun c => if h : c.val ∈ D then v ⟨c, h⟩ else u ⟨c, h⟩

private def splitWords : Words N ≃ (Observed D N → Ans) × (Unobserved D N → Ans) where
  toFun w := (fun c => w c.val, fun c => w c.val)
  invFun p := mergeWords p.1 p.2
  left_inv w := by
    funext c
    by_cases h : c.val ∈ D <;> simp [mergeWords, h]
  right_inv p := by
    apply Prod.ext <;> funext c
    · simp [mergeWords, c.property]
    · simp [mergeWords, c.property]

private def freeFibre (y : D → Ans) : {w : Words N // freeAgrees w y} ≃ (Unobserved D N → Ans) where
  toFun w c := w.val c.val
  invFun u :=
    ⟨mergeWords (fun c => y ⟨c.val.val, c.property⟩) u,
      fun c => dif_pos c.property⟩
  left_inv w := by
    apply Subtype.ext
    funext c
    by_cases h : c.val ∈ D
    · exact (dif_pos h).trans (w.property ⟨c, h⟩).symm
    · exact dif_neg h
  right_inv u := by
    funext c
    exact dif_neg c.property

private theorem agrees_iff (o : Query → Ans) (w : Words N) (y : D → Ans) :
    (fun d : D => fillFree o w d.val) = y ↔ outsideAgrees N o y ∧ freeAgrees w y := by
  constructor
  · intro h
    refine ⟨fun d off => ?_, fun c => ?_⟩
    · exact (dif_neg off).symm.trans (congrFun h d)
    · have eq := congrFun h ⟨c.val.val, c.property⟩
      exact (dif_pos c.val.property).symm.trans eq
  · rintro ⟨outside, free⟩
    funext d
    by_cases h : d.val ∈ N
    · exact (dif_pos h).trans (free ⟨⟨d.val, h⟩, d.property⟩)
    · exact (dif_neg h).trans (outside d h)

theorem table_atom (o : Query → Ans) (y : D → Ans) :
    (𝔼 w : Words N, if (fun d : D => fillFree o w d.val) = y then (1 : ℚ) else 0) =
      if outsideAgrees N o y then 1 / (Fintype.card (Observed D N → Ans) : ℚ) else 0 := by
  simp only [agrees_iff]
  by_cases h : outsideAgrees N o y
  · simp only [h, true_and, if_true]
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, Fintype.card_congr (freeFibre y),
      Fintype.card_congr (splitWords (D := D) (N := N)), Fintype.card_prod, Nat.cast_mul]
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by ring)
  · simp [h]

namespace Book
variable {d : Draw} {V : Type} (B : Book d V) (n : ℕ)

theorem column_atom (P : B.space.Fine → Prop) (y : D → Ans) :
    (∑ b : B.space.Leaf n, if P b.1 ∧ (fun q : D => B.table n b q.val) = y
      then B.space.wt n b else 0) =
    ∑ i : B.space.Fine, if P i ∧ outsideAgrees (B.space.cells i) (B.outside i) y
      then B.space.price i / Fintype.card (Observed D (B.space.cells i) → Ans) else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  by_cases use : P i
  · simp only [use, true_and]
    let test : Words (B.space.cells i) → ℚ :=
      fun w => if (fun q : D => fillFree (B.outside i) w q.val) = y then 1 else 0
    calc
      _ = B.space.price i * (𝔼 p : B.space.Pair n i, test p.1) := by
        simp only [Fintype.expect_eq_sum_div_card, Space.wt, div_eq_mul_inv, ← mul_assoc,
          mul_sum, sum_mul]
        refine sum_congr rfl fun p _ => ?_
        by_cases eq : (fun q : D => fillFree (B.outside i) p.1 q.val) = y
        · simp [Book.table, test, eq]
        · simp [Book.table, test, eq]
      _ = B.space.price i * (𝔼 w : Words (B.space.cells i), test w) := by
        rw [prodMean]
        simp only [ignoreMean]
      _ = _ := by
        unfold test
        rw [table_atom]
        by_cases h : outsideAgrees (B.space.cells i) (B.outside i) y <;> simp [h, div_eq_mul_inv]
  · simp [use]

#print axioms table_atom
#print axioms column_atom
end Book
end
end Uniform2752.Reader.Prep.Measure
