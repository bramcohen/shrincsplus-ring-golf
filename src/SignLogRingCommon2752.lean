import SignLogRingWalk2752
import SignLogRingCompared2752

/-! Common live words for the ring rows. Neither the high byte of any
metadata record nor the high byte above the guard digit participates.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.RingMeta (Ordinary SameInputs SameRows)
open Alias29.U2752.SignerLog.Scan (Seeded retryExtra)
open Alias29.U2752.SignerLog.Scan.TargetStages (owner_seed ownerStart)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Attached.Route (Ring)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

structure Common (s t : MachineState) : Prop where
  header : t.getMem 4096 = s.getMem 4096
  pad : t.getMem 4112 = s.getMem 4112
  height : t.getMem 4376 = s.getMem 4376
  rows : SameRows s t
  guard : t.getByte 5166 = s.getByte 5166
  low : t.getMem 16 = s.getMem 16
  high : t.getMem 24 = s.getMem 24

variable {s t u v entry old d z : MachineState} {n k : ℕ} {p : Place}

theorem Common.start (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (seed' : Seeded entry t) (l : Ordinary s u) (r : Ordinary t v) :
    Common u v := by
  have keep (x : Word) (hx : x = 4376 ∨ x = 5160 ∨ x = 16 ∨ x = 24) :
      v.getMem x = t.getMem x ∧ u.getMem x = s.getMem x := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      exact ⟨r.outside _ (by decide) (by decide) (by decide),
        l.outside _ (by decide) (by decide) (by decide)⟩
  obtain ⟨head,rows⟩ := eq.ordinary l r
  refine ⟨head,r.pad.trans l.pad.symm,?_,rows,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := keep 4376 (by decide)
    exact a.trans (eq.height.trans b.symm)
  · obtain ⟨a,b⟩ := keep 5160 (by decide)
    change extractByte (v.getMem 5160) 6 = extractByte (u.getMem 5160) 6
    rw [a,b]
    exact guard
  · obtain ⟨a,b⟩ := keep 16 (by decide)
    rw [a,b,seed' _ (.inl rfl),seed _ (.inl rfl)]
  · obtain ⟨a,b⟩ := keep 24 (by decide)
    rw [a,b,seed' _ (.inr rfl),seed _ (.inr rfl)]

theorem Common.move (eq : Common s t) (l : Frame s u) (r : Frame t v) : Common u v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r 4096 (by decide),l 4096 (by decide),eq.header]
  · rw [r 4112 (by decide),l 4112 (by decide),eq.pad]
  · rw [r 4376 (by decide),l 4376 (by decide),eq.height]
  · intro i hi j hj
    have := Stores.RingMeta.slot_nat hi
    have safe : Safe (Stores.RingMeta.slot i) := by unfold Safe; omega
    rw [r _ safe,l _ safe,eq.rows i hi j hj]
  · change extractByte (v.getMem 5160) 6 = extractByte (u.getMem 5160) 6
    rw [r 5160 (by decide),l 5160 (by decide)]
    exact eq.guard
  · rw [r 16 (by decide),l 16 (by decide),eq.low]
  · rw [r 24 (by decide),l 24 (by decide),eq.high]

theorem paid_start (ring : Ring retryExtra old d p n k s) (base : Seeded entry old)
    (other : Seeded entry z) (sa : Salt) (a : BitVec 256) (target : ℕ)
    (eq : SameInputs s (ownerStart z sa a p target))
    (guard : (ownerStart z sa a p target).getByte 5166 = s.getByte 5166)
    (l : Ordinary s u) (r : Ordinary ((ownerStart z sa a p target).setPC 0x69cc) v) :
    Common u v := by
  have first : Seeded entry s :=
    fun x hx => (ring.extra x (.inl (.inr (.inl hx)))).trans (base x hx)
  exact Common.start (t := (ownerStart z sa a p target).setPC 0x69cc)
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩ guard first
    (owner_seed other sa a p target) l r

#print axioms Common.start
#print axioms Common.move
#print axioms paid_start
end Alias29.U2752.Signer.Scan.RingRows.Twin
