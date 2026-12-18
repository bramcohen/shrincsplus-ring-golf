import Uniform2754HighSourceBill
import Uniform2754HighSourceCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

abbrev Active (k : Fin 3) (q : ℕ) := 28 < q ∧ q < edgeCut k
def AtEndpoint (k : Fin 3) (e : ℕ) :=
  ∃ i < 98, Active k (i+1) ∧ dest k (i+1) = e

theorem tierCheck : ∀ (k : Fin 3) (i : Fin 98), Active k (i.val+1) →
    i.val+1 ≤ (allocation k.val (i.val+1)).endpoint ∧
    (allocation k.val (i.val+1)).endpoint ≤ 77 ∧
    (allocation k.val (i.val+1)).endpoint = dest k (i.val+1)+1 := by
  unfold Active
  decide +kernel

theorem endpointRange {k : Fin 3} {e : ℕ} (h : AtEndpoint k e) :
    29 ≤ e+1 ∧ e+1 ≤ 77 := by
  obtain ⟨i,hi,hq,rfl⟩ := h
  have g := tierCheck k ⟨i,hi⟩ hq
  dsimp only at g
  unfold Active at hq
  omega

theorem sourceKept {k : Fin 3} {i : ℕ} (hi : i < 98) (hq : Active k (i+1))
    {c : Cell} (v : Cell.valid (i+1+1) c) :
    Cell.kept (dest k (i+1)+1+1) c := by
  have h := tierCheck k ⟨i,hi⟩ hq
  dsimp only at h
  exact keptOfValid (by omega) (by omega) v

theorem reducedBaseline (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (late : ∀ k e, AtEndpoint k e → LateBound k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction) :
    largeBill (during deepRate) ≤ 1531/10^6 := by
  refine baseline (fun k i => if Active k (i+1) then extra k i else 0) ?_ ?_ corr
  · intro k i hi
    by_cases h : Active k (i+1)
    · rw [if_pos h]
      exact early k i hi h
    refine ⟨0,0,0,?_,by positivity,by positivity,by positivity⟩
    simp only [weighted,if_neg h,add_zero,le_refl]
  intro k e _
  by_cases h : AtEndpoint k e
  · exact late k e h
  have zero : grouped k e = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases t : dest k (i+1) = e
    · have v : ¬Active k (i+1) := fun a => h ⟨i,mem_range.mp hi,a,t⟩
      simp only [if_pos t,weighted,if_neg v]
    exact if_neg t
  unfold LateBound
  rw [zero]
  positivity
#print axioms sourceKept
#print axioms reducedBaseline
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
