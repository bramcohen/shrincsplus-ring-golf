import TopHashEntry
import Uniform2752BranchSeg

/-! Statement and proofs; built by the lead before landing.

A pair-ready state with the hash code at the pair entry pc, a valid space, a fitting modulus and the matching
modulus word has a segment of 43 steps, 190 cycles and one block that ends at the saved pc with a saved hash
entry for some answer. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
set_option autoImplicit false

variable {t : MachineState} {im : Image} {base : Word} {p : Nat}

theorem PairReady.saved_seg (h : PairReady t) (block : CodeAt im base code) (pc : t.pc = base + 136)
    (space : Space t) (fit : Fits p) (eq : modulus t = divisor p) :
    KeygenPath.Seg im t 43 190 1
      (fun u => ∃ a, u.pc = base + 308 ∧ TopHash.Saved t u a (t.getReg .x17) (t.getReg .x18) p) := by
  have sim := h.saved block pc space fit eq
  refine (KeygenPath.Seg.of_sim (P := fun u a => u.pc = base + 308 ∧ TopHash.Saved t u a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ c q _ => ⟨⟨q.1,q.2.1⟩,?_⟩))).mono ?_
  · rw [q.2.2]; exact ⟨rfl,rfl,rfl⟩
  · intro v hv
    exact hv

#print axioms PairReady.saved_seg
end Alias29.U2752.TopHash
