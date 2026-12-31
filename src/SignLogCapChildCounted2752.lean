import SignLogCapChildCommit2752
import SignLogCapChildParent2752
import SignLogCapChildUsed2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Matched (Table old)
open Signer.Scan.Stores.OwnerOffer (Entry Tree)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (InstalledParent)
open OwnerMatched (request)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t entry : MachineState} {n m i : Nat} {l : Tree} {P Q : Word → Prop} {h : Hash}

variable {H r : Nat} {count : Nat → Nat} (L : Layout H)

theorem Layout.tipPrior {f : Nat} (hi : 2 ≤ r) (room : count r < L.cap r)
    (frame : f < 0x104000) :
    Signer.OwnerMenu.PriorSlots (L.used count) f (L.base r) (count r) := by
  intro x hx
  have e := (L.used_pool count).entry x hx
  have lo := e.1
  have bound := (L.range hi room).2.1
  have pos : (BitVec.ofNat 64 (L.slot r (count r))).toNat = L.slot r (count r) := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sep := L.margins hi room pos x hx
  rw [pos,Layout.slot] at sep
  exact ⟨e,by omega,sep⟩

theorem Layout.deep {xs : List RowLabel}
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s) (table : Table s n m)
    (installed : InstalledParent s r) (deep : 4 ≤ r)
    (start : (TopHash.start s).toNat = L.base r) (occ : n = count r)
    (room : count r < L.cap r) (mode : s.getReg .x7 = 0)
    (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry)
    (left : Held (L.used count) s i (s.getReg .x17)) (right : Held (L.used count) s i (s.getReg .x18))
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ k (hk : k < n), Record s (old s k) (xs[k]'(lt_trans hk live)))
    (current : decoded (h (request s)) = xs[n]) :
    ∃ t k, k ≤ 7*n+55 ∧ Prefix SignerLog.image h ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      OccupiedFrame (L.used count) s t ∧ Held (L.used (Layout.bump count r)) t (i+1) (TopHash.slot s) ∧ Record t (TopHash.slot s) xs[n] ∧
      TopHash.start t = TopHash.start s ∧ (TopHash.slot t).toNat = (TopHash.slot s).toNat+32 ∧
      extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 ∧
      (extractWord32 (t.getMem (TopHash.slot s+24)) 0).toNat = (h (request s)).toNat % 2^120 % m ∧
      ExtensionMemory s t (TopHash.slot s) := by
  have hi := installed.active.1
  have pos : (TopHash.slot s).toNat = L.slot r (count r) := by
    rw [← table.count,start,occ,Layout.slot]
  have valid := L.pool.entry _ ⟨r,count r,hi,room,pos⟩
  have slot := (L.used_step hi room pos _).mpr (.inr rfl)
  exact deepExtension pc pair table (installed.deep deep) installed.bounds.1 installed.bounds.2
    mode ready clear cache fr choices (L.used_pool count)
    (fun k hk => L.old_used hi room start (by omega : k < count r)) (L.margins hi room pos)
    valid slot (L.used_bump r) left right ok live older current

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
