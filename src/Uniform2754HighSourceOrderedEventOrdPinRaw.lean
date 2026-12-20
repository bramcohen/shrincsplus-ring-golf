import Uniform2754HighSourceOrderedEventOrdPinLabelBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

open ForestJoint ForestMass
variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P A : Finset Pin} {E : Field}
variable (ha : A ⊆ P) (he : ∀ s x, 0 ≤ E s x) (hb : ∀ t, 0 ≤ b t)
local notation "w" => (fun p : Pin => marked b P (Prod.fst p) (Prod.snd p))
local notation "nilB" => (fun _ : ℕ => (0:ℚ))

include he hb
include ha in
theorem bundles_bound (R : ℕ → Finset Site) (N : ℕ) :
    BoundOn A w (bundles R b P E N) (bundles R nilB A E N) := by
  apply bound_prod
  intro t _
  apply bound_prod
  intro x hx
  apply bound_prod
  intro c _
  exact (arc_bound ha he hb (label_bound ha he hb R _) t x c (Or.inl hx)).cluster

theorem joint_raw_le (P : Finset Pin) (N : ℕ)
    (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (ht : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ N) :
    ForestJoint.joint R b P E N ≤
      (∏ p ∈ P, marked b P p.1 p.2) * ∑ U ∈ P.powerset,
        (bundles R nilB U E N).coeff U * ∏ p ∈ P \ U, rawSolo R E p := by
  refine (joint_bundle_le P N hR he hb ht).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun U hu => ?_
  have hs := mem_powerset.mp hu
  have hh := (bundles_bound hs he hb R N).2 U Subset.rfl
  have hn (p : Pin) : 0 ≤ rawSolo R E p := by
    unfold rawSolo
    split
    · exact he _ _
    · exact orph_nonneg he _ _
  have hz : 0 ≤ ∏ p ∈ P \ U, solo R b P E p :=
    prod_nonneg fun p _ => mul_nonneg (hn p) (marked_nonneg hb)
  refine (mul_le_mul_of_nonneg_right hh hz).trans_eq ?_
  simp only [solo,prod_mul_distrib]
  rw [← prod_sdiff hs (f:=fun p => marked b P p.1 p.2)]
  ring

#print axioms joint_raw_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
