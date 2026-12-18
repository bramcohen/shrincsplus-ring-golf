import Uniform2754ChainRadiusProofLateStack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def slots (p : Fin 4 → Prop) := ([0,1,2,3] : List (Fin 4)).filter fun i => decide (p i)

theorem memFirst (p : Fin 4 → Prop) (ds : List (Fin 4)) {i : Fin 4}
    (h : History2754.firstLoss p ds = some i) : p i := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rw [History2754.firstLoss] at h
    split at h
    · cases h;assumption
    exact ih h

theorem squash (p : Fin 4 → Prop) (G : Cards → ℚ) (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    PackedRow.fine 3 (Ordinary2754.cap 3) 3 1 p (f 3) 521 G = trace (slots p) G := by
  have t := expand 3 (fun i => cut3 i 3 (Or.inr rfl)) (slots p) G lim
  unfold PackedRow.fine
  cases e : History2754.firstLoss p [0,1,2,3] with
  | none => exact t
  | some i =>
    dsimp only
    by_cases a : 2 ≤ i.val ∧ (∀ j,p j → j=i)
    · rw [if_pos a]
      have eq : slots p = [i] := by
        have h (j : Fin 4) : p j ↔ j=i := ⟨a.2 j,fun z => z.symm ▸ memFirst p _ e⟩
        unfold slots
        fin_cases i <;> simp [h]
      rw [eq]
      exact roll (cut3 i 1 (Or.inl rfl)) G lim
    rw [if_neg a]
    exact t

#print axioms squash

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
