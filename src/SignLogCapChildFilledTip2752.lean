import SignLogCapChildPrefix2752
import SignLogCapChildStoredTag2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.OwnerTip (w read)
open Signer.OwnerMenu (Entry Choices requested tipExtension)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

variable {entry s t : MachineState} {l : Tree} {h : Hash} {P Q : Word → Prop}
  {count : Nat → Nat} {H r f n : Nat}

variable {depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem Layout.Filled.tip {L : Layout H} {xs : List RowLabel}
    (a : L.Filled count depth modulus value s)
    (e : Signer.OwnerMenu.Entry s (TopSeek.loc l.seek 65) f (L.base r) n)
    (hi : 2 ≤ r) (frame : f < 0x104000) (occ : n = count r) (room : count r < L.cap r)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (fr : Frozen entry s) (choices : Choices entry)
    (act : (Signer.OwnerMenu.args s f (L.base r) n).owner.toNat < 2^(entry.getMem 4376).toNat)
    (cache : CacheOK h entry s) (clear : s.getReg .x26 = 0)
    (ok : xs.Nodup) (live : n < xs.length)
    (labels : ∀ j (hj : j < xs.length), value r j = xs[j])
    (height : depth r = 0) (modEq : modulus r = 256)
    (current : requested h entry s f (L.base r) n = xs[n]) :
    ∃ t k, k ≤ 7*n+1722 ∧ Prefix SignerLog.image h ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      L.Filled (Layout.bump count r) depth modulus value t ∧
      read t (f+4) = L.slot r n+32 ∧
      TopSeek.first t (t.getReg .x4) = w (L.base r) ∧ ExtensionMemory s t (w (L.slot r n)) := by
  subst n
  have recs (j : Nat) (hj : j < count r) :
      Record s (w (L.slot r j)) (xs[j]'(lt_trans hj live)) := by
    rw [← labels]
    exact (a r hi j hj).data
  obtain ⟨t,k,cost,run,pc,rt,node,md,root,ctrl,zero,ct,ft,controls,keep,tree,data,tag,_,last,base,writes⟩ :=
    L.tip e hi frame rfl room ready mode fr choices act cache clear ok live recs current
  have bound := (L.range hi room).2.1
  have pos : (w (L.slot r (count r))).toNat = L.slot r (count r) := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have small : (s.getReg .x4).toNat < 0x104000 := by
    rw [e.ptr,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : f < 2^64)]
    exact frame
  refine ⟨t,k,cost,run,pc,rt,node,md,root,ctrl,zero,ct,ft,controls,
    a.extend hi room pos writes small keep ct choices ft ?_,last,base,writes⟩
  rw [height,modEq,labels _ live]
  exact ⟨tree,data,tipStoredTag tree.1.basic.1 tag⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
