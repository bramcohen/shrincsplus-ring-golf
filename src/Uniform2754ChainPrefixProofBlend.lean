import Uniform2754ChainPrefixProofRaw
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed
variable {g : Fin n → Status} {u b : ℕ} {m : Mask} {f : Bits 4}

def resolve (m : Mask) (k : Bool → ℕ → ℚ) :=
  if m.Nonempty then k false 2 / 4 else k true 0 + (k false 1-k true 1)/2

theorem bill {a : Labeling m (Fin n)} (x : Choices g u b f (role a)) (p : Pick (Fin n))
    (F : ℕ → ℚ) :
    (if p=pickBand g (picked x) then
      (∏ j, basePrice (picked x j) (best (picked x) j)) * F (codeOf (picked x)) else 0) =
      resolve m (fun v h => rawProd g p (picked x) v * F h) := by
  by_cases h : m.Nonempty
  · have ht := (actualFour x).mpr h
    have eq : best (picked x) = mark4 (picked x) := by
      funext j;simp [best,mark4,ht]
    have t := deferral g m x
    rw [eq,resolve,if_pos h,rawNormal,t,codeOf,if_pos ht]
    simp only [discount,if_pos h]
    split <;> ring
  · have ht := mt (actualFour x).mp h
    have eq : best (picked x) = defer (picked x) := by
      funext j;simp [best,defer,ht]
    rw [eq,show codeOf (picked x) = tagOf m (picked x) by simp [codeOf,tagOf,h,ht],rawBlend x F p]
    simp only [blend,resolve,if_neg h]
    ring

theorem peel (g : Fin n → Status) (u b : ℕ) (f : Bits 4) (m : Mask) (p : Pick (Fin n))
    (F : ℕ → (Fin n → Choice) → (Fin n → Fin (radix b)) → ℚ) :
    wholeBase g u b f m (fun r z => F (codeOf r) r z) p =
      resolve m (fun v h => sumRaw g u b f m p v (F h)) := by
  unfold wholeBase sumRaw resolve
  split <;> rename_i h <;> simp only [sum_div,←sum_add_distrib,←sum_sub_distrib]
  all_goals
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro z _
    rw [bill i p (fun t => F t (picked i) z),resolve]
    simp only [h,↓reduceIte]

#print axioms peel
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
