import Uniform2754IncompletePrefixEvent
import Uniform2754IncompletePrefixExplicit
import Uniform2754IncompletePrefixArea
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {ι : Type} [Fintype ι] {u : ι → Stem q} {w : ι → ℚ≥0}
variable {z : Bucket q × Ticket} {f : FrameOf} {b c : ℕ}

def PrimaryCover (u : ι → Stem q) (w : ι → ℚ≥0) (j : Fin 44) (k : Fin 3) (L : ℕ) :=
  ∀ z f, runAt j k L f z →
    1 ≤ ∑ i, (w i : ℚ) * Masks.ind ((u i).here k z ∧ (u i).f = f ∧ (u i).g = L)

private theorem indLe {P Q : Prop} (f : P → Q) : Masks.ind P ≤ Masks.ind Q := by
  by_cases hp : P
  · simp [Masks.ind,hp,f hp]
  simp only [Masks.ind,if_neg hp]
  split <;> norm_num

theorem PrimaryCover.transfer (cov : PrimaryCover u w j k L) (e : runAt j k L f z)
    (P : Stem q → Prop) (le : ∀ i, (u i).here k z → (u i).f = f → (u i).g = L → P (u i)) :
    1 ≤ ∑ i, (w i : ℚ) * Masks.ind (P (u i)) := by
  refine (cov z f e).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w i).property)
  exact indLe fun h => le i h.1 h.2.1 h.2.2

theorem PrimaryCover.area (cov : PrimaryCover u w j k L) (e : ∃ f, runAt j k L f z) :
    1 ≤ ∑ i, (w i : ℚ) * Masks.ind ((u i).rooted k (j.val+1) z) := by
  obtain ⟨f,hf⟩ := e
  refine cov.transfer hf (fun v => v.rooted k (j.val+1) z) ?_
  intro i ok a g
  refine ⟨ok,?_⟩
  rw [a,g]
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := hf
  exact r

theorem PrimaryCover.forest (cov : PrimaryCover u w j k L) (e : Forest.occurs j k L c b z) :
    1 ≤ ∑ i, (w i : ℚ) * Masks.ind ((u i).chosen k (j.val+1) (Forest.group q (j.val+1) L c b) z) := by
  obtain ⟨f,hf,s,hs,lic⟩ := e
  refine cov.transfer hf (fun v => v.chosen k (j.val+1) (Forest.group q (j.val+1) L c b) z) ?_
  intro i ok a g
  refine ⟨ok,s,hs,?_⟩
  rw [a,g]
  exact lic

#print axioms PrimaryCover.area
#print axioms PrimaryCover.forest
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
