import Alias29TreeField

/-! UNTESTED. The two low 64-bit limbs of the secret key in the signing memory,
the companion of `seedAt` (which covers the high 128 bits at addresses 16 and 24).
With the key bytes at address 0, `getMem 0` and `getMem 8` are bits 0..63 and
64..127 of `sk`. Same proof as `seedAt` with `a = 0, 8` and no `seed128` layer. -/
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 4400
set_option maxHeartbeats 180000
noncomputable section

theorem lowLimbsAt {sk : SecretKey} {s : MachineState} (h : At s 0 (bytes sk)) :
    s.getMem 0#64 = sk.extractLsb' 0 64 ∧ s.getMem 8#64 = sk.extractLsb' 64 64 := by
  have part (a : Nat) (hi : a ≤ 8) (al : a%8=0) :
      s.getMem (BitVec.ofNat 64 a) = sk.extractLsb' (8*a) 64 := by
    refine word64 _ _ _ al (by omega) ?_
    intro j hj
    have b : a+j < (bytes sk).length := by simp only [bytes,List.length_map,List.length_range]; omega
    have e := h _ b
    simp only [Nat.zero_add,bytes,List.getElem_map,List.getElem_range] at e
    rw [e]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [BitVec.getLsbD_extractLsb',hi',show 8*j+i<64 by omega,decide_true,Bool.true_and]
    congr 1
    omega
  exact ⟨part 0 (by decide) rfl,part 8 le_rfl rfl⟩
#print axioms lowLimbsAt
end
end Alias29.Images.Tree
