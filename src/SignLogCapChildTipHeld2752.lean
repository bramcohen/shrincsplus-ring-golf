import SignLogCapChildCounted2752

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

theorem keepHeld (keep : OccupiedFrame P s t) (inc : ∀ x, P x → Q x)
    (ok : CacheOK h entry t) (choices : Choices entry) (fr : Frozen entry t)
    {i : Nat} {x : Word} (old : Held P s i x) : Held Q t i x :=
  Held.widen (P := P) (keep.move old.1 old.2.1 old.2.2 ok fr (choices.move fr)) inc

theorem Layout.tip (L : Layout H) {xs : List RowLabel}
    (e : Signer.OwnerMenu.Entry s (TopSeek.loc l.seek 65) f (L.base r) n)
    (hi : 2 ≤ r) (frame : f < 0x104000) (occ : n = count r) (room : count r < L.cap r)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (fr : Frozen entry s) (choices : Choices entry)
    (act : (Signer.OwnerMenu.args s f (L.base r) n).owner.toNat < 2^(entry.getMem 4376).toNat)
    (cache : CacheOK h entry s) (clear : s.getReg .x26 = 0)
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), Record s (w (L.slot r j)) (xs[j]'(lt_trans hj live)))
    (current : requested h entry s f (L.base r) n = xs[n]) :
    ∃ t k, k ≤ 7*n+1722 ∧ Prefix SignerLog.image h ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame (L.used count) s t ∧
      Held (L.used (bump count r)) t 0 (w (L.slot r n)) ∧
      Record t (w (L.slot r n)) xs[n] ∧ read t (L.slot r n+24) = xs[n].val % 256 ∧
      read t (L.slot r n+28) = 0 ∧ read t (f+4) = L.slot r n+32 ∧
      TopSeek.first t (t.getReg .x4) = w (L.base r) ∧ ExtensionMemory s t (w (L.slot r n)) := by
  subst n
  obtain ⟨u,t,k,cost,run,out,ct,ft,keep,tree,tip,_,data,tag,link,zero,last,_⟩ :=
    tipExtension e fr choices (L.tipPrior hi room frame) act cache clear ok live older current
  obtain ⟨pc,rt,node,md,root,ctrl⟩ := tipReturn out e ready mode
  have bound := (L.range hi room).2.1
  have pos : (w (L.slot r (count r))).toNat = L.slot r (count r) := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have area := (L.used_step hi room pos _).mpr (.inr rfl)
  refine ⟨t,k,cost,run,pc,rt,node,md,root,ctrl,zero,ct,ft,tipControls out e,keep,
    ⟨tree,area,tip⟩,data,tag,link,last,?_,tipWrites e out zero⟩
  have al : (w f).toNat % 8 = 0 := by
    rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : f < 2^64)]
    exact e.align
  rw [node,e.ptr,TopSeek.first_eq,TopSeek.word_eq_getWord32 al]
  change (t.getWord32 (w f + 0)).zeroExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  have first := out.start
  unfold Signer.OwnerTip.read at first
  have small := e.list_hi
  rw [show w f + 0 = w f from BitVec.add_zero _,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),first,
    w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
