import SignLogRingCoverage2752
import SignLogOwnerIsolated2752
import SignHeadEarlier
import SignRingSeekFields

/-! Exclude the first unary serial at a sibling write.
See SignLogA5RingBounds2752.md. -/
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace SignerLog.Scan.TargetStages.RingDigits
open Alias29.Images
open Alias29.Images.Fields (Mem seq1 merge4)
open Stores.RingMeta (digitAt)

private theorem end45 (old x : Word) (i : ℕ) (hi : i < 255) :
    (extractByte (merge4 (merge4 old (unpack Alphabet.guard i) 4 true) x 0 false) 5).toNat ≤ 13 := by
  rw [end_bytes _ _ _ _ (by decide),if_neg (by decide),if_pos (by decide),four_nat]
  exact (Alphabet.guardOK i hi).2.1

theorem seq45 (m : Mem) (u v : ℕ) : (extractByte (seq1 m u v 5160) 5).toNat ≤ 13 :=
  end45 (m 5160) (unpack Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025/2025%2025))
    (u/255/255%255) (Nat.mod_lt _ (by decide))

theorem decoder45 {s : MachineState} (base : s.getReg .x2 = 0x18d0) (cs : FieldConstants s) :
    ((decode s).getByte (digitAt 45)).toNat ≤ 13 := by
  have c := cs.keep (t := pre s) (fun q h => pre_frame base q (.inr h))
  change (extractByte ((decode s).getMem 5160) 5).toNat ≤ 13
  rw [after_frame base _ (by decide),MachineState.getMem,
    Fields.collect 0x16dc (pre s) c.alphabet c.divisor]
  exact seq45 _ _ _

#print axioms seq45
#print axioms decoder45
end SignerLog.Scan.TargetStages.RingDigits

namespace Signer.Scan.RingRows.Twin
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt Ordinary item read_digits)
open LogCharge (siblingTag)
open Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail (guard_capacity mark_capacity_all)
open SignerLog.Scan.TargetStages (RingFields)
variable {s t : MachineState} {d i : ℕ}

def LastDigit (s : MachineState) : Prop :=
  (extractByte (s.getMem (addr 45)) 6).toNat ≤ 13

theorem lastDigit (bound : (s.getByte (digitAt 45)).toNat ≤ 13) (run : Ordinary s t) :
    LastDigit t := by
  change (extractByte (t.getMem (Stores.RingMeta.slot 45)) 6).toNat ≤ 13
  rw [run.saved 45 (by decide),item,(read_digits _ _ _ _ _ _).2]
  exact bound

theorem LastDigit.move (bound : LastDigit s) (f : Frame s t) : LastDigit t := by
  unfold LastDigit
  rw [f _ (by decide : Safe (addr 45))]
  exact bound

theorem LastDigit.omit34 (bound : LastDigit s) (ok : InRange d s) (hi : i < width d 45) :
    w (initial i 45 + 256*34) ≠ siblingTag s 45 := by
  intro eq
  have small := hi.trans_le (width_max d 45)
  have other := (ok.sibling 45 (by decide) le_rfl).trans_le (width_max d 45)
  unfold LastDigit at bound
  rw [siblingTag,serial] at eq
  have e := congrArg BitVec.toNat eq
  simp only [w,initial,BitVec.toNat_ofNat] at e
  omega

def fits (s : MachineState) (p : Word) (r : ℕ) : Prop :=
  (s.getMem (p+16) ++ (s.getMem (p+8) ++ s.getMem p)).toNat < 2^121*r

structure CopyBounds (z : MachineState) : Prop where
  guard : fits z 8192 135
  siblings : ∀ j, 2 ≤ j → j ≤ 45 → fits z (slot j) 131

theorem CopyBounds.fields (bounds : CopyBounds s) (k : Fin 4)
    (hg : ∀ x, Row2.Lane x → t.getMem (0x70018 + x) = s.getMem (8192 + x))
    (hs : ∀ j, j < 44 → ∀ x, Row2.Lane x →
      t.getMem (Row2.dst .siblings j + x) = s.getMem (Row2.src 8288 j + x)) :
    RingFields k t := by
  rintro j (rfl|⟨lo,hi⟩)
  · rw [Stores.Menu.guard_triple hg,guard_capacity]
    exact bounds.guard
  · let n := j - 4
    have eq : Row2.src 8288 n = slot (n+2) := by
      change BitVec.ofNat 64 (8288+32*n) = BitVec.ofNat 64 (8224+32*(n+2))
      rw [show 8288+32*n = 8224+32*(n+2) by omega]
    have read := Stores.Menu.sibling_triple hs (i := n) (by dsimp [n]; omega)
    rw [show 4+n = j by dsimp [n]; omega,eq] at read
    rw [read,mark_capacity_all _ _ (by omega) (by omega)]
    exact bounds.siblings (n+2) (by omega) (by dsimp [n]; omega)

#print axioms lastDigit
#print axioms LastDigit.move
#print axioms LastDigit.omit34
#print axioms CopyBounds.fields
end Signer.Scan.RingRows.Twin
end Alias29.U2752
