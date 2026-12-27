import SignOwnerPrefixFields
import SignHeadSources

/-! Statement and proofs; built by the lead before landing.

The 24 replaced owner-prefix slots (the two opening marks, the 21 winning chain marks and
the ring nonce) are bounded from `HeadTrail.Opening` at the selected tip and the two zero
words, whatever the winning answer is and without any bound on the unchanged triples. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (ownerRow observed)
open OwnerCodec (tip)
open OwnerFinish (bank capacity winningMark_bank nonce_capacity mark_capacity)
open Reveal.Opening (Row half quarter record)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix (Opened Replaced)

private theorem mark_cap (k : Fin 4) (i : Nat) (low : 2 ≤ i) (hi : i ≤ 132) :
    capacity k i = 2^121 * 131 := by
  have h := mark_capacity k ⟨i-2,by omega⟩
  dsimp only at h
  rwa [show 2+(i-2) = i by omega] at h

theorem replaced_input {p : Place} {a : BitVec 256} {s : MachineState}
    (opening : Opening (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s))
    (mid : (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s).getMem 0x70cf8 = 0)
    (high : (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s).getMem 0x70d00 = 0)
    (ans : BitVec 256) (i : Nat) (hi : Replaced i) :
    OwnerFinish.input (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s ans i <
        capacity (PathWire.profile p) i := by
  unfold Replaced at hi
  unfold OwnerFinish.input
  generalize tip (ownerRow a (PathWire.profile p))
    (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s = z at opening mid high
  rcases hi with rfl | rfl | hm | rfl
  · rw [OwnerFinish.expected, dif_neg (by omega), OwnerCodec.replacement, if_pos rfl,
      mark_cap _ 2 (by decide) (by decide)]
    exact opening.halfMark
  · rw [OwnerFinish.expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega),
      if_pos rfl, mark_cap _ 3 (by decide) (by decide)]
    exact opening.quarterMark
  · rw [OwnerFinish.expected, dif_pos hm]
    obtain ⟨d,_,eq⟩ := winningMark_bank ans ⟨i-48,by omega⟩
    rw [eq, mark_cap _ i (by omega) (by omega)]
    exact opening.choices _ d
  · rw [OwnerFinish.expected, dif_neg (by omega), OwnerCodec.replacement, if_neg (by omega),
      if_neg (by omega), if_pos rfl, nonce_capacity]
    change (z.getMem 0x70d00 ++ (z.getMem 0x70cf8 ++
      (z.getWord32 (quarter z + 48)).zeroExtend 64)).toNat < 5
    rw [mid, high, BitVec.toNat_append, BitVec.toNat_append,
      BitVec.toNat_setWidth_of_le (by decide)]
    simpa using opening.nonce

theorem opened_of_opening {p : Place} {a : BitVec 256} {q : Hash} {s : MachineState}
    (opening : Opening (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s))
    (mid : (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s).getMem 0x70cf8 = 0)
    (high : (tip (ownerRow a (PathWire.profile p))
      (observed (PathWire.profile p) (ownerRow a (PathWire.profile p)) s) s).getMem 0x70d00 = 0) :
    Opened p a q s := by
  unfold Opened
  dsimp only
  intro i hi
  exact replaced_input opening mid high _ i hi

#print axioms replaced_input
#print axioms opened_of_opening
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
