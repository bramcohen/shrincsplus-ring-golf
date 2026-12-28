import Uniform2752JoinSweep

/-! The unprocessed prefix stays identical to the state at batch entry.
At index one control goes directly to the root combine path. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinBand (Band)
open TopBatch (w small)
open TopSeek (loc)
open LowerSeek (matchedIndex)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

def entry (l : Layer) (j : Nat) :=
  if j = 1 then loc (seekPC l) (matchedIndex (seekPC l)+79) else seekPC l

def Retained (s t : MachineState) :=
  ∀ z, TopBatch.Valid z → (z+4 ≤ 0x2000 ∨ (0x2060 ≤ z ∧ z+4 ≤ 0x80000) ∨
    (0xb2000 ≤ z ∧ z+4 ≤ 0xb2020) ∨ 0xff6000 ≤ z) → TopBatch.read t z = TopBatch.read s z

structure Cursor (l : Layer) (initial : MachineState) (j : Nat) (s : MachineState) : Prop where
  pc : s.pc = entry l j
  frame : s.getReg .x4 = w (base j)
  mode : j ≠ 1 → s.getReg .x7 = 1
  root : s.getReg .x6 = 0x92040
  control : s.getReg .x3 = initial.getReg .x3
  stack : s.getReg .x2 = initial.getReg .x2
  kept : Retained initial s
  ports : TopHash.Ports s
  tree : s.getMem 0x2008 = initial.getMem 0x2008
  frames : Band initial s 0x2060 (base (j+1))
  slots : Band initial s 0xc0000 (start l (j+1))

variable {l : Layer} {initial s t : MachineState} {j : Nat}

theorem Cursor.push (h : Cursor l initial (j+1) s) (step : Move l (j+1) s t)
    (lo : 1 ≤ j) (hi : j+1 < count l) : Cursor l initial j t := by
  have := count_le l
  have addr : base (j+1)-64 = base j := by unfold base;omega
  have root := step.root.trans h.root
  have eq : w (base (j+1)-64) = t.getReg .x6 ↔ j = 1 := by
    rw [addr,root]
    constructor
    · intro e
      have val := congrArg BitVec.toNat e
      rw [small (by unfold base;omega)] at val
      change base j = 0x92040 at val
      unfold base at val
      omega
    · rintro rfl;rfl
  refine ⟨?_,by rw [step.cursor,addr],fun ne => step.mode (mt eq.mp ne),
    root,step.control.trans h.control,step.stack.trans h.stack,?_,step.ports,step.tree.trans h.tree,?_,?_⟩
  · simp only [entry,step.pc,eq]
  · intro z valid safe
    have low : 0xc0000 ≤ start l (j+1) := (list_span hi.le).1
    have stop : buffer l (j+1)+8*capacity l (j+1) ≤ 0xfcf000 := by
      rw [end_eq hi];exact (list_span (j := j+2) hi).2.1
    exact (step.outside z valid (by omega) (by unfold base;omega) (by omega)).trans
      (h.kept z valid safe)
  · intro z zlo up valid
    have bound : base (j+1) ≤ 0xc0000 := by unfold base;omega
    have low : 0xc0000 ≤ start l (j+1) := (list_span hi.le).1
    exact (step.outside z valid (.inr zlo) (.inl up) (.inl (by omega))).trans
      (h.frames z zlo (by unfold base at up ⊢;omega) valid)
  · intro z zlo up valid
    have bound : base (j+1)+64 ≤ 0xc0000 := by unfold base;omega
    exact (step.outside z valid (by omega) (.inr (by omega)) (.inl up)).trans
      (h.slots z zlo (up.trans (earlier (by omega) hi)) valid)

#print axioms Cursor.push
end
end Alias29.U2752.JoinSweep
