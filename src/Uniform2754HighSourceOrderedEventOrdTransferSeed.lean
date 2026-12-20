import Uniform2754HighSourceOrderedEventOrdTransferCounts
import Uniform2754HighSourceOrderedEventOrdTransferOpening

/-! Propagate prices from the empty row before the first root up to
the starting distribution on day ten. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestJoint ForestMass PinFlow

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
  (D : RequestChain RequestRow) (f : ℕ → Slice)
local notation "G" => forestProduct R P E (labels R b P E 46)
local notation "K" => requests R b P E
def matchingRows (t : ℕ) := (D.states t).filter fun y => f t = y.marks
local notation "I" => matchingRows D f

structure EarlyPrices (v : ℕ → RequestRow → ℝ) : Prop where
  start : I 0 = {pureWord ∅}
  unit : v 0 (pureWord ∅) = 1
  nn : ∀ t, t ≤ 9 → ∀ x ∈ I t, 0 ≤ v t x
  push : ∀ t, t ≤ 9 → ∀ y ∈ I (t+1),
    ∑ x ∈ I t, v t x * D.edge t x y ≤ v (t+1) y
  end_le : ∀ y ∈ I 10, v 10 y ≤ D.initial y

private theorem release_nn (hb : ∀ s, 0 ≤ b s) (he : ∀ s y, 0 ≤ E s y) (t : ℕ) :
    0 ≤ released R b P E t := by
  apply prod_nonneg
  intro y _
  apply PinFlow.le_def.mpr
  intro A
  rw [zero_coeff,branch_coeff]
  exact sum_nonneg fun g _ => children_nonneg he (labels_local hb he).nonneg R P t y g

private theorem extend_roots (t : ℕ) :
    G (t+1) 0 = released R b P E t * G t 0 := by
  simp only [forestProduct,prod_range_succ,Nat.zero_add,released]
  exact mul_comm _ _

private theorem push_sum {α : Type} (s u : Finset α) (v w a c : α → ℝ) (d : α → α → ℝ)
    (hv : ∀ x ∈ s, 0 ≤ v x) (hc : ∀ y ∈ u, 0 ≤ c y)
    (ha : ∀ x ∈ s, a x ≤ ∑ y ∈ u, d x y * c y)
    (hw : ∀ y ∈ u, ∑ x ∈ s, v x * d x y ≤ w y) :
    ∑ x ∈ s, v x * a x ≤ ∑ y ∈ u, w y * c y := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (ha x hx) (hv x hx)).trans ?_
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_le_sum fun y hy => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hw y hy) (hc y hy)

theorem opening_of_prices (hb : ∀ s, 0 ≤ b s) (he : ∀ s y, 0 ≤ E s y)
    (hp : ∀ p ∈ P, 10 ≤ p.1)
    (v : ℕ → RequestRow → ℝ) (hv : EarlyPrices D f v)
    (hl : ∀ t, t ≤ 9 → ∀ x ∈ I t, Layer R b P E D f t x) :
    Opening R b P E D f := by
  have aux (t : ℕ) (ht : t ≤ 10) (U : Finset Pin) (hu : U ⊆ latePins t P) :
      (G t 0).coeff (marksAt P t ∪ U) ≤
        ∑ x ∈ I t, v t x * (K t x).coeff U := by
    induction t generalizing U with
    | zero =>
      have hm : marksAt P 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p h
        obtain ⟨ha,hb'⟩ := mem_filter.mp h
        have := hp p ha
        omega
      rw [hv.start,sum_singleton,hv.unit,one_mul,hm,empty_union]
      simp [forestProduct,requests,localWeight,pureWord]
    | succ t ih =>
      let A := marksAt P (t+1) ∪ U
      have hh (V : Finset Pin) (hV : V ⊆ A) :
          (G t 0).coeff (∅ ∪ V) ≤ ∑ x ∈ I t, v t x * (K t x).coeff V := by
        have hsub : V ⊆ latePins t P := by
          intro p h
          rcases mem_union.mp (hV h) with h'|h'
          · obtain ⟨ha,hb'⟩ := mem_filter.mp h'
            exact mem_filter.mpr ⟨ha,by omega⟩
          · obtain ⟨ha,hb'⟩ := mem_filter.mp (hu h')
            exact mem_filter.mpr ⟨ha,by omega⟩
        have hm : marksAt P t = ∅ := by
          apply eq_empty_of_forall_notMem
          intro p h
          obtain ⟨ha,hb'⟩ := mem_filter.mp h
          have := hp p ha
          omega
        rw [← hm]
        exact ih (by omega) V hsub
      have h := append_roots (I t) (v t) _ _ (K t) ∅ A (release_nn R b P E hb he t)
        (by simp) hh
      rw [empty_union] at h
      rw [extend_roots]
      refine h.trans (push_sum _ _ _ _ _ (fun y => (K (t+1) y).coeff U) (D.edge t)
        (hv.nn t (by omega)) (fun y _ => coeff_nonneg (requests_nn R b P E hb he _ y) _)
        (fun x hx => hl t (by omega) x hx U hu) (hv.push t (by omega)))
  intro U hu
  exact (aux 10 le_rfl U hu).trans (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_right (hv.end_le y hy) (coeff_nonneg (requests_nn R b P E hb he _ y) _))

#print axioms opening_of_prices
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
