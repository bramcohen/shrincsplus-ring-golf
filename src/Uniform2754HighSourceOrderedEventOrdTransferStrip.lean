import Uniform2754HighSourceOrderedEventOrdPinSingle

/-! Earlier marks cannot be supplied by a later root. Extract them
from the current factors before convolving with all later roots. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestMass ForestJoint PinFlow

def extractPins (T : Finset Pin) (f : PinFlow Pin) : PinFlow Pin :=
  ⟨fun A => f.coeff (T ∪ A)⟩

theorem extract_mul (T : Finset Pin) (g f : PinFlow Pin)
    (ha : ∀ p ∈ T, Avoids p g) :
    extractPins T (g * f) = g * extractPins T f := by
  apply PinFlow.ext
  funext A
  change (g*f).coeff (T ∪ A) = _
  rw [mul_coeff,mul_coeff]
  have hs (B : Finset Pin) (h : g.coeff B ≠ 0) : ∀ p ∈ T, p ∉ B :=
    fun p hp hb => h (ha p hp B hb)
  have sub : A.powerset ⊆ (T ∪ A).powerset :=
    powerset_mono.mpr subset_union_right
  refine (sum_subset sub ?_).symm.trans (sum_congr rfl ?_)
  · intro B hb hn
    by_cases h : g.coeff B = 0
    · rw [h,zero_mul]
    exfalso
    apply hn
    apply mem_powerset.mpr
    intro p hp
    exact (mem_union.mp (mem_powerset.mp hb hp)).resolve_left (fun ht => hs B h p ht hp)
  · intro B _
    by_cases h : g.coeff B = 0
    · rw [h,zero_mul,zero_mul]
    have eq : (T ∪ A) \ B = T ∪ (A \ B) := by
      ext p
      simp only [mem_sdiff,mem_union]
      specialize hs B h p
      tauto
    rw [eq]
    rfl

theorem avoids_product {ι : Type} [DecidableEq ι] {p : Pin}
    (s : Finset ι) (f : ι → PinFlow Pin)
    (h : ∀ i ∈ s, Avoids p (f i)) : Avoids p (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro A hA
    simp [one_coeff, ne_empty_of_mem hA]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem avoids_forest (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
    (n t : ℕ) {p : Pin} (hp : p.1 ≤ t) :
    Avoids p (forestProduct R P E (labels R b P E 46) n t) := by
  apply avoids_product
  intro i _
  apply avoids_product
  intro x _
  change Avoids p (arc R b P E (46-(t+i+1)) (t+i) x (step x false) *
    arc R b P E (46-(t+i+1)) (t+i) x (step x true))
  exact (avoids_past (by omega)).mul (avoids_past (by omega))

#print axioms extract_mul
#print axioms avoids_forest
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
