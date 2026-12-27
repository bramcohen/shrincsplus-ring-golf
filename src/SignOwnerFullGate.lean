import SignOwnerFullStart

/-! The first-pass saturation branch is always five ordinary instructions.
The original x26 chooses between the saved owner link and a fresh mode-one seek. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

structure Gate (h : Height) (s t : MachineState) (d : Nat → Nat) (i : Nat) : Prop where
  node : Saturated h s d i
  steps : Steps image s 5 5 t
  mem : t.mem = s.mem
  base : t.getReg .x2 = s.getReg .x2
  ctrl : t.getReg .x3 = s.getReg .x3
  choice : (s.getReg .x26 = 0 ∧ OwnerBatch.Restarted h.seek s t ∧ Second h t d) ∨
    (s.getReg .x26 ≠ 0 ∧ OwnerBatch.Refused s t ∧ t.pc = h.link)

theorem Saturated.dispatch (sat : Saturated h s d i) (ctrl : s.getReg .x3 = 0x100000)
    (link : s.getMem 0x100000 = h.link) : ∃ t, Gate h s t d i := by
  by_cases clean : s.getReg .x26 = 0
  · obtain ⟨t,steps,back⟩ :=
      OwnerBatch.full (.owner h.site) sat.pc sat.ready.active.pass clean
    exact ⟨t,sat,steps,back.mem,back.regs _ (by decide),back.regs _ (by decide),
      .inl ⟨clean,back,sat.restart clean back⟩⟩
  · obtain ⟨t,steps,back⟩ :=
      OwnerBatch.veto (.owner h.site) sat.pc sat.ready.active.pass clean (by rw [ctrl]; decide)
    refine ⟨t,sat,steps,back.mem,back.regs _ (by decide),back.regs _ (by decide),
      .inr ⟨clean,back,?_⟩⟩
    rw [back.pc,ctrl,link]
    cases h <;> rfl

theorem Gate.destination (a : Gate h s t d i) :
    (t.pc = h.seek ↔ s.getReg .x26 = 0) ∧ (t.pc = h.link ↔ s.getReg .x26 ≠ 0) := by
  have ne : h.seek ≠ h.link := by cases h <;> decide
  rcases a.choice with ⟨clean,_,next⟩|⟨twins,_,back⟩
  · rw [next.pc]
    exact ⟨iff_of_true rfl clean,iff_of_false ne (fun n => n clean)⟩
  · rw [back]
    exact ⟨iff_of_false (Ne.symm ne) twins,iff_of_true rfl twins⟩

theorem Gate.eval (a : Gate h s t d i) (q : Hash) : Evaluated q s t 5 5 0 := by
  intro fuel
  rw [a.steps.execute,evalWithAnswerFn_map]

theorem Gate.path (a : Gate h s t d i) (q : Hash) : Path h q s t := by
  have mem : HeapKept s t := fun _ _ => congrFun a.mem _
  exact ⟨⟨0,.steps a.steps,(mem.funds h).le⟩,fun _ _ => congrFun a.mem _,
    fun _ => ⟨a.base,a.ctrl,congrFun a.mem _,congrFun a.mem _,fun _ _ => congrFun a.mem _⟩,
    fun _ _ _ => congrFun a.mem _⟩

#print axioms Saturated.dispatch
#print axioms Gate.destination
#print axioms Gate.eval
#print axioms Gate.path
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
