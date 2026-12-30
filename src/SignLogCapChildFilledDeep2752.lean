import SignLogCapChildPrefix2752
import SignLogCapChildStoredTag2752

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

variable {H r : Nat} {count : Nat → Nat} {L : Layout H}

open Signer.OwnerTip (w)
variable {depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

theorem Layout.Filled.deep {xs : List RowLabel}
    (a : L.Filled count depth modulus value s)
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s) (table : Table s n m)
    (installed : InstalledParent s r) (deep : 4 ≤ r)
    (start : (TopHash.start s).toNat = L.base r) (occ : n = count r)
    (room : count r < L.cap r) (mode : s.getReg .x7 = 0)
    (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK h entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry)
    (left : Held (L.used count) s i (s.getReg .x17)) (right : Held (L.used count) s i (s.getReg .x18))
    (ok : xs.Nodup) (live : n < xs.length)
    (labels : ∀ j (hj : j < xs.length), value r j = xs[j])
    (height : depth r = i+1) (modEq : modulus r = m) (hm : m ∈ mods H)
    (current : decoded (h (request s)) = xs[n]) :
    ∃ t k, k ≤ 7*n+55 ∧ Prefix SignerLog.image h ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK h entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      L.Filled (Layout.bump count r) depth modulus value t ∧
      TopHash.start t = TopHash.start s ∧ (TopHash.slot t).toNat = (TopHash.slot s).toNat+32 ∧
      extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 ∧
      (extractWord32 (t.getMem (TopHash.slot s+24)) 0).toNat = (h (request s)).toNat % 2^120 % m ∧
      ExtensionMemory s t (TopHash.slot s) := by
  subst n
  have hi := installed.active.1
  have recs (j : Nat) (hj : j < count r) :
      Record s (w (L.slot r j)) (xs[j]'(lt_trans hj live)) := by
    rw [← labels]
    exact (a r hi j hj).data
  have older (j : Nat) (hj : j < count r) :
      Record s (old s j) (xs[j]'(lt_trans hj live)) := by
    have item := recs j hj
    rw [Layout.slot,← start,w,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at item
    exact item
  obtain ⟨t,k,cost,run,next,rt,x4,x7,x6,x3,zero,ct,ft,ctrl,keep,tree,data,base,last,cell,tag,writes⟩ :=
    L.deep pc pair table installed deep start rfl room mode ready clear cache fr choices
      left right ok live older current
  have pos : (TopHash.slot s).toNat = L.slot r (count r) := by
    rw [← table.count,start,Layout.slot]
  refine ⟨t,k,cost,run,next,rt,x4,x7,x6,x3,zero,ct,ft,ctrl,
    a.extend hi room pos writes installed.bounds.2 keep ct choices ft ?_,base,last,cell,tag,writes⟩
  rw [height,modEq,labels _ live]
  exact ⟨tree,data,joinStoredTag L.height hm tag current⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
