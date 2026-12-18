import Uniform2754ChainRepairGapSignedCount
import Uniform2754ChainRepairGapUnmark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n c u : ℕ} {b : Fin 11} {f : Bits 4} {g : Fin n → Status}
    {m : Mask} {l : Labeling m (Fin n)}
def countBand (g : Fin n → Status) (p : Pick (Fin n)) :=
  (univ.filter fun j => (g j).live=true ∨ p j≠none).card

theorem activeBand (x : Choices g u b.val f (role l)) :
    (activeChoices (picked x)).card = countBand g (pickBand g (picked x)) := by
  unfold activeChoices countBand
  refine congrArg card (filter_congr fun j _ => ?_)
  have h : picked x j ∈ offers (g j) u b.val f (role l j) := List.get_mem ..
  by_cases e : (picked x j).shape=.dark
  · simp [pickBand,band,e,noIdle h e]
  simp [pickBand,band,e]

def shortRaw (b c : ℕ) (g : Status) (p : Option Bool) (q : Choice) :=
  if p=band g q then Masks.ind (admits c q) * basePrice q false *
    (if q.shape≠.dark ∧ (q.shape.atSlot 3).live=true then (2:ℚ)^(4*b+4-(4*b+c+1)) else 1)
  else 0

theorem shortRawEq (u b c : ℕ) (g : Status) (p : Option Bool) (q : Choice) :
    sideRate g u b p * shortRaw b c g p q =
      (if p=band g q then shortCost u b c g false q * Masks.ind (admits c q) else 0) := by
  by_cases h : p=band g q
  · rw [shortRaw,if_pos h,if_pos h,h,shortCost]
    by_cases d : q.shape=.dark
    · simp [band,d,sideRate,basePrice]
    simp only [d,if_false,ne_eq,not_false_eq_true,true_and,chooseBand]
    split <;> ring
  simp [shortRaw,h]

theorem separate (x : Choices g u b.val f (role l)) (c : ℕ) (p : Pick (Fin n)) :
    weight g u b.val p * (∏ j,shortRaw b.val c (g j) (p j) (picked x j)) =
      if p=pickBand g (picked x) then maskFee b c u g (picked x)*discount m else 0 := by
  rw [weight,←prod_mul_distrib]
  simp_rw [shortRawEq]
  split
  · rename_i eq;subst p
    simp only [pickBand,if_true,prod_mul_distrib,unmarked,←Masks.allProduct,maskFee]
    ring
  rename_i h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (if_neg hj)
#print axioms separate
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
