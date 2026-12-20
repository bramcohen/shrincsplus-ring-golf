import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Joint digit tests in a survival block. Each helper carries one word and a mask
of eligible dates. Several dates may use the same helper. The target word is
fixed throughout inclusion-exclusion and the product over helpers.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask

open Finset
open scoped Classical
noncomputable section

variable {T I W : Type} [DecidableEq T] [DecidableEq I] [Fintype I] [Fintype W]

/-- Every required date is served and every forbidden date is missed. -/
def accepts (hit : T → Prop) (required forbidden : Finset T) : Prop :=
  (∀ t ∈ required, hit t) ∧ ∀ t ∈ forbidden, ¬ hit t

theorem expand (hit : T → Prop) (required forbidden : Finset T) :
    (if accepts hit required forbidden then (1 : ℤ) else 0) =
      ∑ D ∈ required.powerset, (-1 : ℤ)^D.card *
        (if ∀ t ∈ D ∪ forbidden, ¬ hit t then 1 else 0) := by
  by_cases miss : ∀ t ∈ forbidden, ¬ hit t
  · have pass (t : T) :
        (if hit t then (1 : ℤ) else 0) = (if ¬hit t then (-1 : ℤ) else 0) + 1 := by
      by_cases h : hit t <;> simp [h]
    rw [show accepts hit required forbidden ↔ ∀ t ∈ required, hit t from
      ⟨fun h => h.1, fun h => ⟨h, miss⟩⟩]
    trans ∏ t ∈ required, if hit t then (1 : ℤ) else 0
    · rw [prod_boole]
      by_cases ok : ∀ t ∈ required, hit t <;> simp [ok]
    simp_rw [pass]
    rw [prod_add]
    refine sum_congr rfl fun D _ => ?_
    have eq : (∀ t ∈ D ∪ forbidden, ¬hit t) ↔ ∀ t ∈ D, ¬hit t :=
      ⟨fun h t ht => h t (mem_union_left _ ht), fun h t ht =>
        (mem_union.mp ht).elim (h t) (miss t)⟩
    rw [prod_ite_zero, prod_const, prod_const_one, mul_one]
    simp only [eq]
    split <;> simp
  · rw [if_neg (fun h => miss h.2)]
    symm
    apply sum_eq_zero
    intro D _
    rw [if_neg (fun h => miss fun t ht => h t (mem_union_right D ht)), mul_zero]

variable (test : W → W → T → Prop) (mask : I → Finset T)

/-- The argument order of test is target, helper, date. -/
def covered (z : W) (y : I → W) (t : T) : Prop :=
  ∃ i, t ∈ mask i ∧ test z (y i) t

def below (z : W) (S : Finset T) : Finset W :=
  univ.filter fun w => ∀ t ∈ S, ¬ test z w t

theorem missed (z : W) (S : Finset T) :
    (univ.filter fun y : I → W => ∀ t ∈ S, ¬covered test mask z y t) =
      Fintype.piFinset (fun i => below test z (mask i ∩ S)) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, below]
  constructor
  · intro h i t ht pass
    exact h t (mem_inter.mp ht).2 ⟨i, (mem_inter.mp ht).1, pass⟩
  · rintro h t ht ⟨i, hi, pass⟩
    exact h i t (mem_inter.mpr ⟨hi, ht⟩) pass

/-- Signed computation using only single-word counts at the fixed target. -/
def score (required forbidden : Finset T) (z : W) : ℤ :=
  ∑ D ∈ required.powerset, (-1 : ℤ)^D.card *
    ∏ i, ((below test z (mask i ∩ (D ∪ forbidden))).card : ℤ)

theorem score_eq (required forbidden : Finset T) (z : W) :
    score test mask required forbidden z =
      ((univ.filter fun y : I → W =>
        accepts (covered test mask z y) required forbidden).card : ℤ) := by
  rw [←sum_boole]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [←mul_sum, sum_boole, missed, Fintype.card_piFinset, Nat.cast_prod]

#print axioms score_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
