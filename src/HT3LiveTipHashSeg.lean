import TopHashEntry
import Uniform2752BranchSeg

/-! Statement and proofs; built by the lead before landing.

A tip-ready state with the hash code at the entry pc, a valid space, a fitting modulus and the matching
modulus word has a segment of 62 steps, 209 cycles and one block that ends at the saved pc with a saved hash
entry for some answer. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
set_option autoImplicit false

variable {t : MachineState} {im : Image} {base : Word} {p : Nat}

theorem TipReady.saved_seg (h : TipReady t) (block : CodeAt im base code) (pc : t.pc = base)
    (space : Space t) (fit : Fits p) (eq : modulus t = divisor p) :
    KeygenPath.Seg im t 62 209 1
      (fun u => ∃ a, u.pc = base + 308 ∧ TopHash.Saved t u a (TopHash.nonce t) 0 p) := by
  refine KeygenPath.Seg.of_sim
    (P := fun u a => u.pc = base + 308 ∧ TopHash.Saved t u a (TopHash.nonce t) 0 p) ?_
  refine (h.saved block pc space fit eq).conseq le_rfl ?_
  intro u a c hp _
  obtain ⟨e1,e2,e3⟩ := hp
  rw [e3]
  exact ⟨⟨e1,e2⟩,rfl,rfl,rfl⟩

#print axioms TipReady.saved_seg
end Alias29.U2752.TopHash
