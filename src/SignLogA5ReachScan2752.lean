import SignLogA5ReachResume2752

/-! The first physical scan duplicated at its own endpoint. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (cur selected)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word} {q : Word}

open RowWindow (Charge)

theorem scanOnce (h : Hash) (p : Place) (st : Reload.BucketState d c s s xs q) :
    ∃ u, Charge h s u 0 14 ∧ RootScan h p d c s s u u xs q := by
  have l := st.left.caller.scan
  obtain ⟨u,v,i,j,left,right,li,rj,both,pc⟩ :=
    both_scans l.pc l.pc l.ready l.ready rfl st.first st.first
  have out : Scanned (scanning d s) (scanning d s) u u xs := by
    refine ⟨both.left,both.left,rfl,?_,?_⟩
    · intro nil
      exact ⟨(both.empty nil).1,(both.empty nil).1⟩
    · intro w ws eq
      obtain ⟨reg,_,mem,_⟩ := both.next w ws eq
      exact ⟨reg,reg,mem,mem⟩
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [pc]
    split <;> cases d <;> decide
  have off : OffCursor s u := (out.off l.root).1
  have walk := OwnerWalk.ordinary h p (cursorStable off) (cursorStable off)
    left left li li outside rfl
  have pre := Issue.OwnerExit.stopped h left outside
  have dry := drySteps pre left
  have bill : Charge h s u 0 i := ⟨fun _ ok => .steps left (.next ok),i,pre,by omega⟩
  refine ⟨u,bill.weaken li,walk,⟨i,dry,li⟩,⟨i,dry,li⟩,out,pc,off_frames off off st.inv,
    fun x hx => cursorLive off (st.live x hx),?_⟩
  rintro x ys rfl
  have used : ∀ z ∈ x::ys, Stores.OwnerOffer.Entry z := fun z hz => (st.live z hz).entry st.inv.left
  have ls : (cur s).toNat < 0x104000 := by rw [cur,l.root]; decide
  obtain ⟨ul,ua⟩ := scan_suffix l.ready out.left (st.first.keep (t := scanning d s) rfl) used ls
  exact ⟨ul,ul,ua,ua⟩

#print axioms scanOnce
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
