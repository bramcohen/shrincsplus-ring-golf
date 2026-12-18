import Uniform2754ChainRadiusProofSum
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

theorem fixedInvoice (q z : ℕ) (d : Fin 4) (late : 2 ≤ d.val) (i : ℕ) (hi : 11 ≤ i) :
    Wide.invoice q z 32 d i = Wide.invoice q z 32 d 11 := by
  have e (a : ℕ) (ha : 11 ≤ a) : Wide.depth 32 d a = 8-d.val := by
    unfold Wide.depth
    split_ifs <;> omega
  have zero : 2^(d.val+1) - 2^(9-(8-d.val)) = (0:ℕ) := by
    rw [show 9-(8-d.val)=d.val+1 by omega,Nat.sub_self]
  simp only [Wide.invoice,e i hi,e 11 le_rfl,zero,mul_zero]

theorem floorConst (q z : ℕ) (d : Fin 4) (late : 2 ≤ d.val) (i : ℕ) (hi : 11 ≤ i) :
    History2754.floorDue q z d i = History2754.floorDue q z d 11 := by
  unfold History2754.floorDue
  apply le_antisymm
  · apply le_inf'
    intro j _
    exact inf'_le _ (mem_univ (⟨j.val,by omega⟩ : Fin (i+1)))
  · apply le_inf'
    intro j _
    by_cases small : j.val ≤ 11
    · exact inf'_le _ (mem_univ (⟨j.val,by omega⟩ : Fin (11+1)))
    · dsimp
      rw [fixedInvoice q z d late j.val (by omega)]
      exact inf'_le _ (mem_univ (⟨11,by decide⟩ : Fin (11+1)))

theorem fineConst (q z total i j : ℕ) (hi : 11 ≤ i) (hj : 11 ≤ j)
    (v : Fin 4 → Prop) (rule : Rules) (fuel : ℕ) :
    PackedRow.fine q z total i v rule fuel = PackedRow.fine q z total j v rule fuel := by
  unfold PackedRow.fine
  dsimp only
  split
  · rename_i d _
    split
    · rename_i h
      rw [floorConst q z d h.1 i hi,floorConst q z d h.1 j hj]
    · rfl
  · rfl

theorem runConst (c : Context) (q i j wh : ℕ) (hi : 11 ≤ i) (hj : 11 ≤ j)
    (debits : Fin 4 → ℕ) (d : Fin 4) (m v : Mask) (s : Selection) :
    PackedRow.run c q i wh debits d m v s =
    PackedRow.run c q j wh debits d m v s := by
  unfold PackedRow.run PackedRow.oneMask
  simp only [fineConst _ _ _ i j hi hj]

#print axioms runConst
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
