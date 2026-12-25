import Alias29RingStage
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

open Digest Loop Retry FieldTree.Sr
noncomputable section
variable {s n k i x t q P} {seed : BitVec 128} {v u : MachineState} {y c z d}


theorem remainingWith (driver : MsUFSpec) {seed : BitVec 128} {P : Guard} (g : Conditions seed P) (q : Word → Query) :
    Pre.Remaining (beginSearch seed) P q (Ready seed P q) := by
  intro s n k i x t h v y c p
  unfold beginSearch
  refine Pre.sbind (m₂:=142117430 + 102) (reachSearch h g.input p) ?_ (by decide)
  intro u z d e
  refine SimRun.then_steps_var (M:=102) (SimRun.map (fromResult y z) (searchWith driver h g.input g.first p e)) ?_
  rintro w _ b ⟨r,f,rfl⟩ _
  obtain ⟨l,n,m,a,j⟩ := tail (entryConditions h g.input p).sp (returned h g.input p e f)
  refine ⟨_,_,_,m,a,?_ ,?_⟩
  rotate_left
  ·
    have hf := report h g p e f j
    generalize fromResult y z r = res at hf ⊢
    cases res <;> exact hf
  obtain ⟨A,B,C⟩ := tally e.cost f.cost m
  exact ⟨A.trans (Nat.add_le_add_left (by decide) _),B.trans (by decide),C⟩
#print axioms remainingWith
end
end Alias29.Images.Ring
