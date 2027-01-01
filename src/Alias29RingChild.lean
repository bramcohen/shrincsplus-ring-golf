import Alias29RingBody

set_option debug.skipKernelTC false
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

shrincs_block selectBody := symRun {} (part 91 3) (pc 91) 60
shrincs_block loadSeed := symRun {} (part 94 6) (pc 94) 60
shrincs_block selectLeft := symRun {} (part 119 2) (pc 119) 60
shrincs_block modLeft := symRun {} (part 121 1) (pc 121) 60
shrincs_block selectRight := symRun {} (part 122 2) (pc 122) 60
shrincs_block modRight := symRun {} (part 124 1) (pc 124) 60
shrincs_block loadPair := symRun {} (part 125 11) (pc 125) 60

def tmp := [Reg.x6,.x7]
theorem norm {z : Nat} {v : Word} (lt : z < 4098) (h : v = BitVec.ofNat 64 z) :
    reduce v = BitVec.ofNat 64 (z%2049) := by
  subst v
  apply BitVec.eq_of_toNat_eq
  unfold reduce
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat]
  split
  · rw [BitVec.toNat_ofNat];omega
  · rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem childLeft (s : MachineState) (hp : s.pc = pc 119) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 3 ∧ t.pc = pc 122 ∧
      t.getReg .x6 = reduce (s.getReg .x22 <<< (1:Nat)) ∧ RegsPreserved [.x6] s t ∧ t.mem = s.mem := by
  have h := run 119 2 selectLeft (by decide) s hp trivial
  have p : (selectLeft.res.toState s).pc = if (s.getReg .x22 <<< (1:Nat)).ult (s.getReg .x23) then pc 122 else pc 121 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 121 1 modLeft (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change (s.getReg .x22 <<< (1:Nat)) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x6] (selectLeft.res.toState s) (modLeft.res.toState (selectLeft.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x6] s (selectLeft.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

theorem childRight (s : MachineState) (hp : s.pc = pc 122) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 3 ∧ t.pc = pc 125 ∧
      t.getReg .x7 = reduce (s.getReg .x6 + 1#64) ∧ RegsPreserved [.x7] s t ∧ t.mem = s.mem := by
  have h := run 122 2 selectRight (by decide) s hp trivial
  have p : (selectRight.res.toState s).pc = if (s.getReg .x6 + 1#64).ult (s.getReg .x23) then pc 125 else pc 124 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 124 1 modRight (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change (s.getReg .x6 + 1#64) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x7] (selectRight.res.toState s) (modRight.res.toState (selectRight.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x7] s (selectRight.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

theorem childPair (s : MachineState) (hp : s.pc = pc 119) (w : s.getReg .x23 = 2049#64)
    {i : Nat} (hi : i < 2049) (c : s.getReg .x22 = BitVec.ofNat 64 i) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 6 ∧ t.pc = pc 125 ∧
      t.getReg .x6 = BitVec.ofNat 64 (2*i%2049) ∧ t.getReg .x7 = BitVec.ofNat 64 ((2*i+1)%2049) ∧
      RegsPreserved tmp s t ∧ t.mem = s.mem := by
  obtain ⟨u,a,h,l,p,r,v,m⟩ := childLeft s hp w
  obtain ⟨t,b,h',l',p',r',v',m'⟩ := childRight u p ((v _ (by decide)).trans w)
  have e : u.getReg .x6 = BitVec.ofNat 64 (2*i%2049) := by
    rw [r,c,Tree.shl_ofNat,pow_one,Nat.mul_comm]
    exact norm (by omega) rfl
  refine ⟨_,_,h.trans h',by omega,p',(v' _ (by decide)).trans e,?_,?_,m'.trans m⟩
  · rw [r',e,bv_ofNat_add,norm (by omega) rfl,show (2*i%2049+1)%2049 = (2*i+1)%2049 by omega]
  · intro z hz
    simp only [tmp,List.mem_cons,List.not_mem_nil,or_false] at hz
    exact (v' z (by simp;tauto)).trans (v z (by simp;tauto))
#print axioms childPair
end Alias29.Images.Ring
