import SignLogCapChildPlaced2752
import SignLogCapChildScanStep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Suspension invariant". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert renaming Layout → ChildLayout
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Signer.OwnerTip (w)
open TopSeek (word)
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure SavedIndex {H : Nat} (L : ChildLayout H) (s : MachineState) (j n k : Nat) : Prop where
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = w (L.slot (peer j n) k)

variable {H i j k m n r : Nat} {s t u : MachineState} {L : ChildLayout H}
    {occ depth modulus : Nat → Nat} {values : Nat → Nat → RowLabel}
    {l : OwnerOffer.Tree} {p : Word} {x : RowLabel} {zs : List RowLabel}

theorem partner_slot (b : L.Window s (peer j n) r) :
    partner s j n k = w (L.slot (peer j n) k) := by
  rw [partner,record,b.baseEq,atByte,w,← BitVec.ofNat_add]
  rfl

theorem ScanData.save (b : ScanData L occ depth modulus values s j n k m i x zs)
    (step : word t (framePtr j) 24 = atByte n)
    (cur : word t (framePtr j) 28 = partner s j n (k+r+1)) :
    SavedIndex L t j n (k+r+1) := by
  have small := b.row.small
  exact ⟨by rw [step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)],
    cur.trans (partner_slot b.other)⟩

theorem SavedIndex.append (b : SavedIndex L s j n k) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (valid : Entry p) (writes : ExtensionMemory s t p) :
    SavedIndex L t j n k := by
  have addr := frame_nat hi
  have off : (24 : Word).toNat = 24 := rfl
  have atCursor : (framePtr j+24).toNat = (framePtr j).toNat+24 :=
    BitVec.toNat_add_of_lt (by omega)
  have keep := writes.frames valid (framePtr j+24) (by omega) (by omega)
    (by rw [ptr]; simp)
  have fields (q : Nat) (hq : q = 24 ∨ q = 28) :
      word t (framePtr j) q = word s (framePtr j) q := by
    have align : alignToDword (BitVec.ofNat 64 q) = 24 := by rcases hq with rfl|rfl <;> rfl
    rw [word,word,align,keep]
  exact ⟨by rw [fields 24 (by decide),b.step],(fields 28 (by decide)).trans b.cursor⟩

theorem ScanData.pending (b : ScanData L occ depth modulus values s j n k m i x zs)
    (a : SavedIndex L s j n k) (g : Hash) (pc : s.pc = l.seek)
    (ptr : s.getReg .x4 = framePtr j) (parent : L.Window s j (occ j)) (room : occ j < L.cap j) :
    ∃ t, Prefix SignerLog.image g ownerStop s t 15 ∧ AtRow (siteHeight l) s t j n k :=
  b.row.pendingLog g b.low pc ptr (parent.room room) (a.cursor.trans (partner_slot b.other).symm)

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
