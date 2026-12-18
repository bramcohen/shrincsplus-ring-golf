import Alias29RingBlocks
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

def next (x y : Word) := (x <<< (1:Nat)) + (y &&& 1)
def reduce (x : Word) := if x.ult 2049#64 then x else x - 2049#64
def right (s : MachineState) := next (s.getReg .x6) (s.getReg .x7)

theorem dropO (s : MachineState) (hp : s.pc = pc 41) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 2 ∧ t.pc = pc 43 ∧
      t.getReg .x6 = reduce (s.getReg .x6) ∧ RegsPreserved [.x6] s t ∧ t.mem = s.mem := by
  have h := run 41 1 condO (by decide) s hp trivial
  have p : (condO.res.toState s).pc = if (s.getReg .x6).ult (s.getReg .x23) then pc 43 else pc 42 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 42 1 reduceO (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change s.getReg .x6 - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x6] (condO.res.toState s) (reduceO.res.toState (condO.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x6] s (condO.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

def clob := [Reg.x6,.x7,.x26,.x27]
theorem dropS (s : MachineState) (hp : s.pc = pc 34) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 7 ∧ t.pc = pc 41 ∧
      t.getReg .x6 = right s ∧ t.getReg .x7 = s.getReg .x7 >>> (1 : Nat) ∧
      t.getReg .x26 = s.getReg .x7 &&& 1 ∧ t.getReg .x27 = reduce (right s ^^^ 1) ∧
      RegsPreserved clob s t ∧ t.mem = s.mem := by
  have h := run 34 6 turn (by decide) s hp trivial
  have p : (turn.res.toState s).pc = if (right s ^^^ 1).ult (s.getReg .x23) then pc 41 else pc 40 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,rfl,rfl,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 40 1 reduceS (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
    · change (right s ^^^ 1) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved clob (turn.res.toState s) (reduceS.res.toState (turn.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved clob s (turn.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

#print axioms dropO
#print axioms dropS
end Alias29.Images.Ring
