import SignLogCapChildBankReturn2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Lazy (count)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
variable {h : Height} {s t entry : MachineState} {i j n k : Nat} {c : Nat → Nat} {v : Nat → Nat → RowLabel}
variable {g : Hash} {pos : Word}
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket (Site)
variable {a : BitVec 256}
open Alias29.U2752.LogHeads.Bucket renaming rowTag → bankTag
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (MenuSame)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (rebase tipValue)

theorem byteSame (a : MenuSame entry s) (lt : n < 616) (side : i < 2) :
    selectByte s n i = selectByte entry n i := by
  rw [selectByte,selectByte,MachineState.getByte,MachineState.getByte,a.high]
  rw [alignToDword_toNat,Signer.OwnerTip.w,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem tipSame (a : MenuSame entry s) (tab : Menu.Table entry) (g : Hash)
    (lt : n < 616) (small : j < 64) :
    tipValue g s j (selectByte s n 0) (selectByte s n 1) =
    tipValue g entry j (selectByte entry n 0) (selectByte entry n 1) := by
  have low : selectByte entry n 0 < 25 := tab.1 (2*n) (by omega)
  have high : selectByte entry n 1 < 25 := by
    rw [selectByte,Nat.add_assoc]
    exact tab.1 (2*n+1) (by omega)
  rw [byteSame a lt (by decide : 0 < 2),byteSame a lt (by decide : 1 < 2)]
  rw [tipValue,tipValue,a 4320 (by decide) (.inl (by decide)),
    a.half_eq g small (by decide : 0 < 2) low,a.half_eq g small (by decide : 1 < 2) high]

theorem tipLimit (f : Frames h t c v) (leaf : h.count ≤ j) (hi : j < 2*h.count) :
    (childLayout h).cap j ≤ 616 := by
  have min : 2 ≤ h.count := by cases h <;> decide
  have lo : 2 ≤ j := by omega
  obtain ⟨cap,_,eq,limit⟩ := (f.placed.cells j (by omega) hi).capacity
  rw [f.placed.bases j lo hi,f.placed.limits j lo hi,
    Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot] at eq
  have := limit leaf
  omega

theorem Inputs.rebased (a : Inputs h g entry lists v) (f : Frames h t c v) (w : MachineState)
    (choices : Signer.OwnerMenu.Choices (rebase entry w)) :
    Inputs h g (rebase entry w) lists v := by
  have patch := MenuSame.patch entry w
  have dep := patch 4376 (by decide) (.inl (by decide))
  have pos := patch 4320 (by decide) (.inl (by decide))
  refine ⟨?_,choices,dep.trans a.depth,a.table.high (fun z hz => patch.high z (by omega)),?_⟩
  · rw [pos]
    refine ⟨a.listsOK.labels,a.listsOK.nodup,a.listsOK.cap,a.listsOK.join,?_⟩
    intro j leaf hi n live
    have min : 2 ≤ h.count := by cases h <;> decide
    have max := (Heap.width h).2
    have lt := live.trans_le ((a.listsOK.cap j (by omega) hi).trans (tipLimit f leaf hi))
    rw [tipSame patch a.table g lt (by omega : j-h.count < 64)]
    exact a.listsOK.tip j leaf hi n live
  · intro k hk
    rw [patch.degree_eq]
    exact a.degree k hk

#print axioms byteSame
#print axioms tipSame
#print axioms tipLimit
#print axioms Inputs.rebased
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
