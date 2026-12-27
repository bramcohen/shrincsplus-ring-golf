import SignHeadLimits
import SignHT3OpenPath

/-! Statement and proofs; built by the lead before landing.

The HT3 components of `HeadTrail.Inputs` come from the executed opening: the opposite quotient
bound is `AtHT2.fixed` read through `out.oppositeLo` and `out.oppositeHi`, the index 3 nonce is
the leaf nonce `out.leafNonce` below 5, and the index 3 first label is the first sibling of the
opened path with its Merkle bound. The three lower layers (indices 0 to 2) are supplied
individually. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
open HT3 (low high value)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem other_eq_opposite {d u : MachineState} {p : Place} (out : HT3.Output p.2.2.2.val d u) :
    other p d = value (u.getMem 0x70d08) (u.getMem 0x70d10) := by
  unfold other
  try dsimp only
  rw [out.oppositeLo, out.oppositeHi]

theorem inputs_of_ht2 {d s u : MachineState} {p : Place} (pr : Prior p d s)
    {S : OpenScan} {t : Top2752 S.toScan} {o : Opened}
    (z : Blank d) (r : HT3.Opening.AtHT2 d u S t p o)
    (n0 : (nonces pr 0).toNat < 8) (n1 : (nonces pr 1).toNat < 3)
    (n2 : (nonces pr 2).toNat < 8)
    (f0 : labels pr 0 < 131 * 2^120) (f1 : labels pr 1 < 131 * 2^119)
    (f2 : labels pr 2 < 131 * 2^119) : Inputs pr := by
  have fixed := r.fixed
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [other_eq_opposite r.out]
    exact fixed.2.1
  · apply four
    · exact n0
    · exact n1
    · exact n2
    · have h := fixed.1
      rw [r.out.leafNonce] at h
      exact h
  · apply four
    · exact f0
    · exact f1
    · exact f2
    · have h := r.opened.head.2
      show HT3.label d p.2.2.2.val < 131 * 2^120
      unfold HT3.label
      dsimp only
      rw [h.read]
      exact h.bound

#print axioms other_eq_opposite
#print axioms inputs_of_ht2
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
