import SignRingChain2752
import SignLogRingReplies2752

/-! Read back the exact writes of each path and guard test.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

def painted (s : MachineState) (p a : Word) :=
  if a = p+16 then s.getReg .x15 else
  if a = p+8 then s.getReg .x14 else
  if a = p+0 then s.getReg .x13 else s.getMem a

structure Marked (s t : MachineState) (p tag : Word) : Prop extends Hold s t where
  base : t.getReg .x4 = s.getReg .x4
  serial : t.getReg .x28 = s.getReg .x28
  value : Value s t
  memory : ∀ a, t.getMem a =
    if s.getReg .x28 = tag then painted s p a else s.getMem a

theorem path_write (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4 ∧ t.pc = pc 197 ∧ Marked s t (s.getReg .x30) (s.getReg .x29) := by
  have a := symRun_sound cmpPath (here 193 1 (by decide)) s hp True.intro
  let u := cmpPath.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x29) then pc 197 else pc 194 := rfl
  by_cases hit : s.getReg .x28 = s.getReg .x29
  · simp [hit] at p
    have room : Room (u.getReg .x30) := slot
    have d := symRun_sound putPath (here 194 3 (by decide)) u p (by
      simp only [Result.obligs,putPath.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
    · intro r _; cases r <;> rfl
    · intro z hz
      change (putPath.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putPath.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval,E.eval] at hz <;> exact room.excluded _ (by decide) hz
    · intro z
      rw [if_pos hit]; rfl
  · simp [hit] at p
    refine ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,
      rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro z
    rw [if_neg hit]; rfl

theorem guard_write (hp : s.pc = pc 197) :
    ∃ t k, Steps image s k k t ∧ k ≤ 5 ∧ t.pc = pc 202 ∧ Marked s t 8192 (s.getReg .x31) := by
  have a := symRun_sound cmpGuard (here 197 1 (by decide)) s hp True.intro
  let u := cmpGuard.res.toState s
  have p : u.pc = if !(s.getReg .x28 == s.getReg .x31) then pc 202 else pc 198 := rfl
  by_cases hit : s.getReg .x28 = s.getReg .x31
  · simp [hit] at p
    have d := symRun_sound putGuard (here 198 4 (by decide)) u p True.intro
    refine ⟨_,_,a.trans d,by decide,rfl,⟨?_,?_⟩,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
    · intro r hr; cases r <;> first | exact absurd hr (by decide) | rfl
    · intro z hz
      change (putGuard.res.toState u).getMem z = u.getMem z
      apply memEval_frame
      simp only [putGuard.res,List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl) <;> rintro rfl <;>
        simp only [Addr.eval] at hz <;> exact absurd hz (by decide)
    · intro z
      rw [if_pos hit]; rfl
  · simp [hit] at p
    refine ⟨_,_,a,by decide,p,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,
      rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro z
    rw [if_neg hit]; rfl


#print axioms path_write
#print axioms guard_write
end Alias29.U2752.Signer.Scan.RingRows.Twin
