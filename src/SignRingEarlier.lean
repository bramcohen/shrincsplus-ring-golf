import SignHeadEarlier
import SignRingSeekFields

/-! Statement and proofs; built by the lead before landing.

At the owner seek the ring copy has written the guard and the 44 sibling triples into the fields
1 and 4 to 47 of the packing area. Their numeric bounds follow from bounds on the words of the
pre-copy state `z` that the copy read, so `Earlier` at the seek needs only the bounds of those
words and the uniform bound on the revealed marks. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

open OwnerFinish (capacity)

variable {old d s : MachineState} {p : Place} {pr : Prior p d s}

theorem earlier_of_copy (w : HeadTrail pr) (k : Fin 4) {z : MachineState}
    (hg : ∀ x, Row2.Lane x → s.getMem (0x70018 + x) = z.getMem (8192 + x))
    (hs : ∀ i, i < 44 → ∀ x, Row2.Lane x →
      s.getMem (Row2.dst .siblings i + x) = z.getMem (Row2.src 8288 i + x))
    (guard : (z.getMem (8192 + 16) ++ (z.getMem (8192 + 8) ++ z.getMem 8192)).toNat <
      capacity k 1)
    (sib : ∀ i, i < 44 → (z.getMem (Row2.src 8288 i + 16) ++
      (z.getMem (Row2.src 8288 i + 8) ++ z.getMem (Row2.src 8288 i))).toNat < capacity k (4+i))
    (src : ∀ l, ∀ j, j < count l →
      (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat < 2^121 * 131) :
    Earlier k s := by
  apply earlier_of_bounds w k
  · rw [Stores.Menu.guard_triple hg]
    exact guard
  · intro i lo hi
    have e := Stores.Menu.sibling_triple hs (i := i - 4) (by omega)
    have b := sib (i - 4) (by omega)
    rw [show 4 + (i - 4) = i by omega] at e b
    rw [e]
    exact b
  · exact src

#print axioms earlier_of_copy
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
