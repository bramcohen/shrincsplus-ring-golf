import Top2752ScanRoot
import Top2752KeygenTie

/-!
# The `first` and `picked` fields of the keygen tie

Status: proves the `first` and `picked` fields of `KeygenTie.Tie` for the choices of `Seek` and
`Pass` below; not shown: the `leaves` field (reaching `Seek` from the leaf phase) and the
`retry` field (recovery from `Pass … (.retry x)`).

Definitions. `seekAt ls z`: `At` at frame 1 of the keygen image (`b = 0x1148`) with the root
shapes, no twins elsewhere and the initial half, and `TopCall.Saved z 0x1020`.
`passAt T o w`: some start state `s` with `RootOut 0x1148 T s w o`, and `TopCall.Saved w 0x1020`.

Statements. `first_field`: from `seekAt ls z`, `firstPass (triples ls)` runs within `rootBound`
steps with `c.blocks ≤ rootBound`, `c.cycles ≤ 130 * c.blocks + 4 * rootBound` and `passAt`.
`picked_field`: `passAt T (.picked a c) w` is already the terminal offer state for
`KeygenTie.narrow (a.val, c.val)`, after zero steps.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem lists_lo : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat := by
  decide +kernel

/-- The control word lies between the frames and the lists. -/
theorem ctrl_touch {S : Shape} (w : Wf S) : ¬ Touch S 0xb2000 := by
  have e : (0xb2000 : Word).toNat = 0xb2000 := rfl
  rintro (⟨-, b⟩ | ⟨i, hi, a⟩)
  · rw [e] at b; omega
  · have hi' := (wf_nodes S w i hi).2
    rcases a with a | a | ⟨a, -⟩
    · have := congrArg BitVec.toNat a; rw [e, addr_nat' hi'] at this; omega
    · have := congrArg BitVec.toNat a; rw [e, frame_nat hi' (by decide)] at this; omega
    · have := lists_lo i hi'; rw [e] at a; omega

theorem ctrl_frame : (0xb2000 : Word) ≠ frameAt 1 24 := fun h => by
  have := congrArg BitVec.toNat h
  rw [frame_nat (by decide) (by decide)] at this
  exact absurd this (by decide)

def seekAt (ls : List Leaf) (z : MachineState) : Prop :=
  At (TopCombine.loc 0x1148 141) (triples ls) 1 rootShapes.1 rootShapes.2 false z
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩ ∧ TopCall.Saved z 0x1020

def passAt (T : Leaves) (o : Outcome) (w : MachineState) : Prop :=
  (∃ s, RootOut 0x1148 T s w o) ∧ TopCall.Saved w 0x1020

theorem saved_out {T : Leaves} {s t : MachineState} {o : Outcome} (sv : TopCall.Saved s 0x1020)
    (h : RootOut 0x1148 T s t o) : TopCall.Saved t 0x1020 := by
  have wl := root_kids.wl
  have wr := root_kids.wr
  cases o with
  | picked a c =>
    obtain ⟨-, regs, mem, -⟩ := h
    exact ⟨(regs .x3 (by decide)).trans sv.ctrl,
      (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame).trans sv.link⟩
  | retry x =>
    obtain ⟨-, -, u, -, regs, mem, -, -, -, -, keep, same⟩ := h
    exact ⟨((keep .x3 (by decide)).trans (regs .x3 (by decide))).trans sv.ctrl,
      ((same _).trans (mem _ (ctrl_touch wl) (ctrl_touch wr) ctrl_frame)).trans sv.link⟩

theorem first_field (ls : List Leaf) (z : MachineState) (h : seekAt ls z) :
    SimRun Keygen.Image2752.image z (firstPass (triples ls)) rootBound (fun w o c =>
      c.blocks ≤ rootBound ∧ c.cycles ≤ 130 * c.blocks + 4 * rootBound ∧
        passAt (triples ls) o w) :=
  (first_run HT3.Matched.keygen TopCall.keygen (triples ls) h.1).conseq le_rfl
    (fun w o c ⟨ro, f⟩ hs => ⟨by have := f.2; omega, by have := f.1; omega,
      ⟨z, ro⟩, saved_out h.2 ro⟩)

theorem picked_field (T : Leaves) (a c : Tree) (w : MachineState)
    (h : passAt T (.picked a c) w) :
    ∃ k cyc z, k ≤ 0 ∧ cyc ≤ 0 ∧ Steps Keygen.Image2752.image w k cyc z ∧
      TopCall.Terminal 0x1148 z (some (KeygenTie.narrow (a.val, c.val))) ∧
      TopCall.Saved z 0x1020 := by
  obtain ⟨⟨s, ro⟩, sv⟩ := h
  exact ⟨0, 0, w, le_rfl, le_rfl, Steps.refl w, ro.2.2.2, sv⟩

#print axioms first_field
#print axioms picked_field

end Alias29.U2752.Top.Mem
