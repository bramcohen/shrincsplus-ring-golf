import Alias29JointRestore
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr FieldTree.Sr.Path
set_option Elab.async false

set_option maxHeartbeats 30000 in
theorem fromSpill (s : MachineState) :
    (stack s).getMem (s.getReg .x2 + 18446744073709551608#64) = s.getReg .x24 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551544#64) = s.getReg .x8 ∧
    (stack s).getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 := by
  exact ⟨spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551608#64⟩) (e:=.reg .x24) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551600#64⟩) (e:=.reg .x23) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551592#64⟩) (e:=.reg .x22) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551584#64⟩) (e:=.reg .x21) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551576#64⟩) (e:=.reg .x20) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551568#64⟩) (e:=.reg .x19) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551560#64⟩) (e:=.reg .x18) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551552#64⟩) (e:=.reg .x9) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551544#64⟩) (e:=.reg .x8) (os:=[]) rfl trivial,
    spill.res.toState_getMem_of_read s (cfg:={}) (k:=⟨some (.reg .x2),18446744073709551536#64⟩) (e:=.reg .x1) (os:=[]) rfl trivial⟩

theorem savedStack (s : MachineState) (q : Nat) (hq : q+80=(s.getReg .x2).toNat) :
    ∀ x ∈ saves q s, (stack s).getMem (BitVec.ofNat 64 x.1) = x.2 := by

  have b (i : Nat) (hi : i ≤ 72) :
      s.getReg .x2 + BitVec.ofNat 64 (2^64-80+i) = BitVec.ofNat 64 (q+i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  obtain ⟨r24,r23,r22,r21,r20,r19,r18,r9,r8,r1⟩ := fromSpill s
  intro x h
  simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only

  · exact (congrArg (stack s).getMem (b 72 (by decide)).symm).trans r24
  · exact (congrArg (stack s).getMem (b 64 (by decide)).symm).trans r23
  · exact (congrArg (stack s).getMem (b 56 (by decide)).symm).trans r22
  · exact (congrArg (stack s).getMem (b 48 (by decide)).symm).trans r21
  · exact (congrArg (stack s).getMem (b 40 (by decide)).symm).trans r20
  · exact (congrArg (stack s).getMem (b 32 (by decide)).symm).trans r19
  · exact (congrArg (stack s).getMem (b 24 (by decide)).symm).trans r18
  · exact (congrArg (stack s).getMem (b 16 (by decide)).symm).trans r9
  · exact (congrArg (stack s).getMem (b 8 (by decide)).symm).trans r8
  · exact (congrArg (stack s).getMem (b 0 (by decide)).symm).trans r1

theorem savedBounds (s : MachineState) (q : Nat) :
    ∀ x ∈ saves q s, q ≤ x.1 ∧ x.1 < q+80 := by
  intro x h
  simp only [saves,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
#print axioms savedStack
end Alias29.Images.Ring
