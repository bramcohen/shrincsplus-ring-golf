import Uniform2754OrderedPinHistory
import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

open Partial
variable {n : ℕ}


theorem partition {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p]
    (s : Finset (Fin n)) (A : Fin n → Finset X)
    (ha : ∀ j z, z ∈ A j ↔ (p z ↔ j ∈ s)) :
    (univ.filter fun x : Fin n → X => (univ.filter fun j => p (x j)) = s) =
      Fintype.piFinset A := by
  ext x
  simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,ha]
  rw [Finset.ext_iff]
  simp

theorem partition_sum {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p]
    (A : Prop → Finset X) (ha : ∀ hit z, z ∈ A hit ↔ (p z ↔ hit))
    (f : (Fin n → X) → ℚ) :
    ∑ x, f x = ∑ s : Finset (Fin n), ∑ x ∈ Fintype.piFinset (fun j => A (j ∈ s)), f x := by
  rw [←sum_fiberwise (s:=univ) (g:=fun x : Fin n → X => univ.filter fun j => p (x j))]
  exact sum_congr rfl fun s _ => sum_congr (partition p s _ (fun j => ha (j ∈ s))) (fun _ _ => rfl)

theorem filter_mem {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] (x : X) :
    x ∈ univ.filter p ↔ p x := by simp

theorem slice_mem (w : Path) (hit : Prop) (z : Sample) :
    z ∈ slice w hit ↔ (z.1.1 = w.site 36 ↔ hit) := by
  unfold slice
  exact filter_mem (fun x : Sample => x.1.1 = w.site 36 ↔ hit) z

def bound (n : ℕ) :=
  ∑ s : Finset (Fin n), (∏ j : Fin n, mass (j ∈ s)) *
    endQuote (fun j : Fin n => state (j ∈ s))

theorem sample_sum (w : Path) (hw : (w.site 0).val < 16) :
    (∑ x : Fin n → Sample,
      avg (finalMean w (path ⟨(w.site 0).val,hw⟩ ∘ x))) ≤ bound n := by
  rw [partition_sum (fun x : Sample => x.1.1 = w.site 36) (slice w) (slice_mem w),bound]
  apply sum_le_sum
  intro s _
  exact endMeanBound (key:=owner ⟨(w.site 0).val,hw⟩) (Or.inl rfl) hw
    (fun j => history w hw (j ∈ s))

#print axioms sample_sum
