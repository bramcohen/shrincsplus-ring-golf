import Uniform2754LateCensusDpStep
import Mathlib.Data.List.Sort

/-! Mask order disappears when a non-boundary history is normalized. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp

def ordered (l : List ℕ) := l.mergeSort (fun a b => a ≤ b)

theorem ordered_perm (l : List ℕ) : (ordered l).Perm l := List.mergeSort_perm _ _

theorem ordered_sorted (l : List ℕ) : (ordered l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) l
  simpa only [ordered,decide_eq_true_eq] using h

theorem ordered_eq {l r : List ℕ} (p : l.Perm r) : ordered l = ordered r :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (ordered_sorted l) (ordered_sorted r)
    ((ordered_perm l).trans (p.trans (ordered_perm r).symm))

theorem normalized_eq (live : ℕ) (pending : Bool) (count flags bucket : ℕ)
    {l r a b : List ℕ} (p : l.Perm r) (q : a.Perm b) :
    normalize ⟨live,pending,count,flags,l,a,bucket⟩ =
      normalize ⟨live,pending,count,flags,r,b,bucket⟩ := by
  change Hist.mk _ _ _ _ (ordered l) (ordered a) _ =
    Hist.mk _ _ _ _ (ordered r) (ordered b) _
  rw [ordered_eq p,ordered_eq q]

theorem step_perm (mask test pad : ℕ) {l r a b : List ℕ} (p : l.Perm r) (q : a.Perm b) :
    (stepMasks mask test pad l a).1.Perm (stepMasks mask test pad r b).1 ∧
    (stepMasks mask test pad l a).2.Perm (stepMasks mask test pad r b).2 := by
  match test with
  | 0 => exact ⟨p,q.cons _⟩
  | 1 => exact ⟨p.cons _,q⟩
  | 2 =>
    simp only [stepMasks,List.length_map,p.length_eq]
    exact ⟨(p.map _).append (.refl _),q⟩
  | _+3 => exact ⟨p,q⟩

#print axioms normalized_eq
#print axioms step_perm
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
