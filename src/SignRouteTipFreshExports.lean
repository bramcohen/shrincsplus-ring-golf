import LowerLeafFresh
import SignRouteTipNext

/-! Specializing the common fresh packet to exported leaves zero
and one recovers the original two lower tip answers. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr tipPC)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b : MachineState} {h : Hash}
namespace Fresh
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)

private theorem same_packet {a c : Nat → Word} (eq : ∀ k < 8, a k = c k) :
    TopHash.packet a = TopHash.packet c := by
  have packed : packWords (8*1) a = packWords (8*1) c := by
    apply BitVec.eq_of_toNat_eq
    rw [packWords_toNat,packWords_toNat]
    apply Finset.sum_congr rfl
    intro k hk
    rw [eq k (Finset.mem_range.mp hk)]
  rw [TopHash.packet,TopHash.packet,mkQuery,mkQuery,packed]

theorem first_result (l : Layer) (h : Hash) (u : MachineState) :
    result l h 0 (u.getMem 0xb2008) (limb u 0) = firstAnswer l h u := by
  have eq : TopHash.packet (words l 0 (u.getMem 0xb2008) (limb u 0)) =
      LowerFrames.Packet.query l u := by
    apply same_packet
    intro k hk
    interval_cases k <;> cases l <;> rfl
  have tag : header l 0 (limb u 0) = LowerFrames.Packet.tag l u := by cases l <;> rfl
  rw [result,tag,eq]
  rfl

theorem second_result (l : Layer) (h : Hash) (tree : Word) (a : Nat → Word) :
    result l h 1 tree a = secondResult l h tree a := by
  have eq : TopHash.packet (words l 1 tree a) = TopHash.packet (secondWords l tree a) := by
    apply same_packet
    intro k hk
    interval_cases k <;> cases l <;> rfl
  have tag : header l 1 a = secondHeader l a := by cases l <;> rfl
  rw [result,tag,eq]
  rfl

theorem second_result_export (l : Layer) (h : Hash) (u : MachineState) :
    result l h 1 (u.getMem 0xb2008) (limb u 1) = secondAnswer l h u := by
  rw [second_result]
  rfl

#print axioms first_result
#print axioms second_result_export
end Fresh
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
