import Uniform2754HighSourceOrderedEventOrdTransferCover
import Uniform2754HighSourceOrderedEventOrdTransferStrip

/-! Remove the common future root forest from the step inequality.
Only one date's root and request factors occur in the local comparison. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace RequestForest
open ForestJoint ForestMass PinFlow

theorem append_roots {ι : Type} (I : Finset ι) (w : ι → ℝ) (g f : PinFlow Pin)
    (k : ι → PinFlow Pin) (T A : Finset Pin)
    (hg : 0 ≤ g) (ha : ∀ p ∈ T, Avoids p g)
    (h : ∀ U ⊆ A, f.coeff (T ∪ U) ≤ ∑ i ∈ I, w i * (k i).coeff U) :
    (g*f).coeff (T ∪ A) ≤ ∑ i ∈ I, w i * (g*k i).coeff A := by
  change (extractPins T (g*f)).coeff A ≤ _
  rw [extract_mul T g f ha]
  simp only [mul_coeff,mul_sum]
  rw [sum_comm (s := I)]
  refine sum_le_sum fun B _ => ?_
  simp only [mul_left_comm (w _) (g.coeff B),← mul_sum]
  exact mul_le_mul_of_nonneg_left (h _ sdiff_subset) (coeff_nonneg hg _)

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
local notation "L" => labels R b P E 46
local notation "G" => forestProduct R P E L

def requests (t : ℕ) (x : RequestRow) : PinFlow Pin :=
  PinFlow.C (localWeight b P E t x) *
    ((∏ y ∈ x.marks, branch R P E L t y) *
      ∏ y : Site, PinFlow.through (t,y) (branch R P E L t y) ^ x.hidden y)

def released (t : ℕ) : PinFlow Pin := ∏ y ∈ R t, branch R P E L t y

def marksAt (P : Finset Pin) (t : ℕ) := P.filter fun p => p.1 = t

theorem pending_eq (t : ℕ) (x : RequestRow) :
    pending R b P E t x =
      (G (46-t) t * requests R b P E t x).coeff (latePins t P) := by
  rw [pending,requests,remainder,mul_left_comm _ (PinFlow.C _),C_mul_coeff,mul_assoc]

theorem split_roots (t : ℕ) (ht : t ≤ 44) :
    G (46-t) t = G (46-(t+1)) (t+1) * released R b P E t := by
  rw [show 46-t = 46-(t+1)+1 by omega]
  simp [released,forestProduct,prod_range_succ',Nat.add_comm 1,Nat.add_assoc,mul_comm]

variable (D : RequestChain RequestRow) (f : ℕ → Slice)

def Layer (t : ℕ) (x : RequestRow) : Prop :=
  ∀ U ⊆ latePins (t+1) P,
    (released R b P E t * requests R b P E t x).coeff (marksAt P (t+1) ∪ U) ≤
      ∑ y ∈ (D.states (t+1)).filter (fun y => f (t+1) = y.marks),
        D.edge t x y * (requests R b P E (t+1) y).coeff U

theorem step_of_layer (hR : ∀ s, R s = ∅ ∨ ∃ x, R s = {x})
    (he : ∀ s x, 0 ≤ E s x) (hb : ∀ s, 0 ≤ b s)
    (t : ℕ) (ht : t ≤ 44) (x : RequestRow) (h : Layer R b P E D f t x) :
    pending R b P E t x ≤
      ∑ y ∈ D.states (t+1), D.edge t x y * atCut R b P E f (t+1) y := by
  have hs : latePins t P = marksAt P (t+1) ∪ latePins (t+1) P := by
    ext p
    simp only [latePins,marksAt,mem_filter,mem_union]
    by_cases h : p ∈ P
    · simp only [h,true_and]
      omega
    · simp [h]
  have hg : 0 ≤ G (46-(t+1)) (t+1) := by
    apply PinFlow.le_def.mpr
    intro U
    rw [zero_coeff,forest_coeff R P E L hR]
    exact budget_nonneg he (labels_local hb he).nonneg _ _ _
  have ha : ∀ p ∈ marksAt P (t+1), Avoids p (G (46-(t+1)) (t+1)) :=
    fun _ hp => avoids_forest R b P E _ _ (mem_filter.mp hp).2.le
  rw [pending_eq,split_roots R b P E t ht,mul_assoc,hs]
  simp only [atCut,pending_eq,mul_ite,mul_zero,← sum_filter]
  exact append_roots _ _ _ _ _ _ _ hg ha h

#print axioms step_of_layer
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
