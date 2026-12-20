import Uniform2754HighSourceOrderedEventOrdPinFactor

/-! First coefficients of the joint root product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P : Finset Pin} {E : Field}
  {m t s N : ℕ} {x c u : Site}

theorem prod_first {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → PinFlow Pin)
    (h : ∀ i, (f i).coeff ∅ = 1) (p : Pin) :
    (∏ i ∈ S, f i).coeff ∅ = 1 ∧
    (∏ i ∈ S, f i).coeff {p} = ∑ i ∈ S, (f i).coeff {p} := by
  induction S using Finset.induction_on with
  | empty => simp [one_coeff]
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha,mul_coeff_empty,single_mul (h a) ih.1,ih.2,h,ih.1,one_mul]
    exact ⟨rfl,rfl⟩

theorem branch_unit {L : ForestJoint.Label} :
    (branch R P E L t x).coeff ∅ = 1 := by
  simp [branch,mul_coeff_empty,leg]

theorem branch_first (p : Pin) :
    (branch R P E (labels R b P E N) t x).coeff {p} =
    ∑ c ∈ kids {x}, (arc R b P E (N-(t+1)) t x c).coeff {p} := by
  rw [two_kids,sum_pair (distinct x)]
  exact single_mul arc_unit arc_unit p

def value (R : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field) (N : ℕ)
    (p : Pin) : Field := fun t x => (branch R P E (labels R b P E N) t x).coeff {p}

theorem forest_first (p : Pin) :
    (forestProduct R P E (labels R b P E N) N 0).coeff {p} =
    ∑ t ∈ range N, ∑ x ∈ R t, value R b P E N p t x := by
  unfold forestProduct
  simp only [zero_add]
  rw [(prod_first _ _ (fun i => (prod_first _ _ (fun x => branch_unit) p).1) p).2]
  refine sum_congr rfl fun t _ => ?_
  exact (prod_first _ _ (fun x => branch_unit) p).2

theorem value_past {p : Pin} (ht : p.1 ≤ t) :
    value R b P E N p t x = 0 := by
  rw [value,branch_first]
  exact sum_eq_zero fun _ _ => avoids_past ht _ (mem_singleton_self p)

theorem value_nonneg (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (p : Pin) :
    0 ≤ value R b P E N p t x := by
  rw [value,branch_first]
  refine sum_nonneg fun y _ => ?_
  change 0 ≤ ForestJoint.leg R P E (label R b P E (N-(t+1))) t x y {p}
  unfold ForestJoint.leg
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg (he _ _) (label_nonneg hb he _ _ _ _)

theorem before_step (he : ∀ a y, 0 ≤ E a y) (hb : ∀ a, 0 ≤ b a) (ht : t < s) :
    value R b P E N (s+1,u) t x ≤
      ∑ c ∈ kids {x}, E t c * value R b P E N (s+1,u) (t+1) c := by
  rw [value,branch_first]
  refine sum_le_sum fun y _ => ?_
  have hne : (t+1,y) ≠ (s+1,u) := by simp; omega
  have hnn := value_nonneg (R := R) (P := P) (N := N) (t := t+1) (x := y) he hb (s+1,u)
  have hnm := mul_nonneg (he t y) hnn
  change ForestJoint.leg R P E (label R b P E (N-(t+1))) t x y {(s+1,u)} ≤ _
  simp only [ForestJoint.leg,singleton_ne_empty,mem_singleton,hne,false_and,↓reduceIte]
  by_cases hn : N ≤ t+1
  · rw [Nat.sub_eq_zero_of_le hn,label]
    simpa using hnm
  rw [show N-(t+1) = N-(t+1+1)+1 by omega]
  simp only [label]
  split
  · rwa [mul_zero]
  · simp only [bond,mem_singleton,hne,↓reduceIte,one_mul,erase_eq_of_notMem
      (show (t+1,y) ∉ ({(s+1,u)} : Finset Pin) by simpa using hne)]
    rw [value,branch_coeff]
    exact le_rfl

#print axioms before_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
