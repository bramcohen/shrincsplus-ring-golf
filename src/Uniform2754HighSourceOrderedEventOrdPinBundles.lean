import Uniform2754HighSourceOrderedEventOrdPinCluster
import Uniform2754HighSourceOrderedEventOrdPinPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

open ForestMass ForestJoint
variable (R : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field) (N : ℕ)

def bundles : PinFlow Pin :=
  ∏ t ∈ range N, ∏ x ∈ R t, ∏ c ∈ kids {x}, cluster (arc R b P E (N-(t+1)) t x c)

def rawSolo (p : Pin) : ℝ :=
  if p.2 ∈ kids (R (p.1-1)) then E (p.1-1) p.2 else orph R E p.1 p.2

def solo (p : Pin) : ℝ :=
  rawSolo R E p * marked b P p.1 p.2

variable {R b E}

theorem peel_forest (he : ∀ s x, 0 ≤ E s x) (hb : ∀ t, 0 ≤ b t) :
    Peel (forestProduct R P E (labels R b P E N) N 0) (bundles R b P E N) := by
  unfold forestProduct bundles
  simp only [zero_add]
  apply peel_prod
  intro t _
  apply peel_prod
  intro x _
  rw [two_kids,prod_pair (distinct x)]
  have ha (c : Site) : 0 ≤ arc R b P E (N-(t+1)) t x c := by
    apply le_def.mpr
    intro A
    change 0 ≤ leg R P E (label R b P E (N-(t+1))) t x c A
    unfold leg
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact mul_nonneg (he _ _) (label_nonneg hb he _ _ _ _)
  exact (peel_cluster arc_unit (ha _)).mul (peel_cluster arc_unit (ha _))

theorem solo_le (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (he : ∀ s x, 0 ≤ E s x)
    (hb : ∀ t, 0 ≤ b t) {s : ℕ} (hs : s < N) (u : Site) :
    (forestProduct R P E (labels R b P E N) N 0).coeff {(s+1,u)} ≤
      solo R b P E (s+1,u) := by
  simp only [solo,rawSolo,Nat.add_sub_cancel]
  by_cases h : u ∈ kids (R s)
  · rw [if_pos h]
    exact first_direct hR he hb hs h
  rw [if_neg h]
  have eq : mass R E (s+1) u = orph R E (s+1) u := by simp [mass,orph,ForestMass.source,h]
  rw [← eq]
  exact first_le hR he hb hs

theorem joint_bundle_le (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y})
    (he : ∀ s x, 0 ≤ E s x) (hb : ∀ t, 0 ≤ b t) (ht : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ N) :
    ForestJoint.joint R b P E N ≤ ∑ A ∈ P.powerset,
      (bundles R b P E N).coeff A * ∏ p ∈ P \ A, solo R b P E p := by
  rw [joint_coeff R _ E b hR N]
  have h := peel_forest (R:=R) P N he hb
  refine (le_def.mp h.bound P).trans ?_
  rw [mul_coeff]
  refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (coeff_nonneg h.rest A)
  refine prod_le_prod (fun p _ => coeff_nonneg h.nn {p}) ?_
  rintro ⟨s,u⟩ hp
  have hs := ht _ (mem_sdiff.mp hp).1
  cases s with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hs.1)
  | succ s => exact solo_le P N hR he hb hs.2 u

#print axioms joint_bundle_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
