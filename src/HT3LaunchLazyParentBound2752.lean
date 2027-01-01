import HT3LaunchLazyParent2752

/-! A parent appends at most one local output. Charge descendants
only for the slots still free at entry. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k n b x y p q : Nat}

theorem Outcome.child_bound (f : Outcome m h s u z c d j n b p q)
    (lo : 2 ≤ j) (hi : j < 206) :
    volume c (2*j) + volume c (2*j+1) + b ≤
      volume capacity (2*j) + volume capacity (2*j+1) + 1 ∧
    bill c (2*j) + bill c (2*j+1) + n ≤ bill capacity (2*j) + bill capacity (2*j+1)
      + max (stopCost j) (resumeCost j + insertCost j) := by
  have inv := (f.root lo).inventory
  have left := inv.volume_le (show 2 ≤ 2*j by omega) (by omega)
  have right := inv.volume_le (show 2 ≤ 2*j+1 by omega) (by omega)
  have l := inv.bill_le (show 2 ≤ 2*j by omega) (by omega)
  have r := inv.bill_le (show 2 ≤ 2*j+1 by omega) (by omega)
  have top : j < 412 := by omega
  have count := f.added
  have price := f.cost
  rw [volume_node d lo top,volume_node c lo top,f.length] at count
  rw [bill_node d lo top,bill_node c lo top,f.length,Nat.mul_add _ (c j)] at price
  have unit : rate j = resumeCost j + insertCost j + returnCost j := by rw [rate,if_pos hi]
  rcases f.result with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at price <;> omega

theorem bottom_totals (lo : 206 ≤ j) (hi : j < 412) :
    volume capacity j ≤ 24 ∧ bill capacity j ≤ 5520 ∧ stopCost j = 68 := by
  have lim := bottom_cap lo hi
  have left := tip_size (show 412 ≤ 2*j by omega)
  have right := tip_size (show 412 ≤ 2*j+1 by omega)
  rw [bottom_mass _ lo hi,bottom_bill _ lo hi,left,right,stopCost,
    if_neg (show ¬ (2 ≤ j ∧ j < 206) by omega)]
  have unit : 185 + returnCost j ≤ 280 := by unfold returnCost; omega
  have cost := Nat.mul_le_mul unit lim
  exact ⟨by omega,by omega,rfl⟩

theorem Outcome.parents_bound (f : Outcome m h s u z c d j n b p q)
    (lo : 103 ≤ j) (hi : j < 206) : b ≤ 49 ∧ n ≤ 12182 ∧ n + 147*b ≤ 19385 := by
  obtain ⟨blocks,steps⟩ := f.child_bound (by omega) hi
  have cap : capacity j ≤ 144 := by
    unfold capacity Uniform2752.Top.cap Uniform2752.Top.row
    split_ifs <;> first | decide | omega
  obtain ⟨l,x,left⟩ := bottom_totals (show 206 ≤ 2*j by omega) (by omega)
  obtain ⟨r,y,right⟩ := bottom_totals (show 206 ≤ 2*j+1 by omega) (by omega)
  have kids := bottom_cap (show 206 ≤ 2*j by omega) (by omega)
  have resume : resumeCost j ≤ 86 := by unfold resumeCost; omega
  have insert : insertCost j ≤ 1056 := by unfold insertCost; omega
  have failed : stopCost j ≤ 172 := by
    rw [stopCost,if_pos ⟨by omega,hi⟩,left,right]
    omega
  omega

#print axioms Outcome.child_bound
#print axioms bottom_totals
#print axioms Outcome.parents_bound
end Alias29.U2752.HT3.Launch.Group.Lazy
