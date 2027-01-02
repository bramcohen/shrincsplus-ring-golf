import HT3DiscloseRecords

/-! The actual HT3 disclosure from PC 0x1d68 up to the next signer
stage at PC 0x1e00, including the call-free oracle simulation. -/

namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (Leaf)
open Uniform2752.Visit.HT3 (disclose3 disclose3M)
open Uniform2752.CountScreen (newNX)
open Scan
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {s t u v : MachineState} {n r : Nat} {h : Hash}
  {lf : Leaf} {ds : List Nat} {xs : List Node}

structure Entry (s : MachineState) : Prop where
  pc : s.pc = 0x1d68
  base : s.getReg .x2 = 0x18d0
  bound : Retained.selectedLeaf s < 412

structure Done (s t : MachineState) (ds : List Nat) (xs : List Node) : Prop where
  pc : t.pc = 0x1e00
  base : t.getReg .x2 = 0x18d0
  frame : Reveal.Frame s t 0x70a80 0x70c90
  decoded : Decoded t ds
  records : Records t xs

theorem Done.kept (a : Done s t ds xs) : Retained.Kept s t :=
  Retained.Kept.below a.frame (by decide)

theorem Done.selected (a : Done s t ds xs) :
    Retained.selectedLeaf t = Retained.selectedLeaf s := by
  rw [Retained.selectedLeaf, Retained.selectedLeaf, a.frame 0x1100 (by decide)]

theorem Done.output (a : Done s t ds xs) (out : UpperDecode.Output .three s r) :
    UpperDecode.Output .three t r := by
  intro i
  rw [← out i, a.frame]
  have hi : i.val < 22 := i.isLt
  left
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Raw instruction count plus postcondition. The oracle is unconstrained. -/
structure Run (s t : MachineState) (lf : Leaf) (ds : List Nat) : Prop where
  steps : Steps image s 563 566 t
  done : Done s t ds (disclose3 lf ds)

theorem Run.eval (a : Run s t lf ds) (h : Hash) : LeafMark.Runs .sign h s t 563 566 0 :=
  LeafAll.steps a.steps

theorem Run.sim (a : Run s t lf ds) :
    SimRun image s (disclose3M lf ds) 563 (fun u ys c =>
      u = t ∧ ys = disclose3 lf ds ∧ c = ⟨563,566,0,0⟩ ∧ Done s u ds ys) := by
  refine (SimRun.of_steps_val (disclose3 lf ds) a.steps).conseq le_rfl ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨rfl,rfl,rfl,a.done⟩

/-- It suffices to know the selected records in the split bank. -/
theorem run (entry : Entry s) (d : Decoded s ds) (shape : Shape lf) (src : Source s lf ds) :
    ∃ t, Run s t lf ds := by
  obtain ⟨t,steps,pc,base,frame,writes⟩ := Reveal.Top.run entry.pc entry.base entry.bound
    (fun i hi => (d.loaded i hi).trans_lt (d.bound i hi))
  refine ⟨t,steps,pc,base,frame,d.keep frame,d.size shape,?_,fun _ hi => d.small shape hi⟩
  intro i hi
  rw [← src.value d shape hi]
  exact writes i hi

/-- A decoded rank, with the full retained leaf present at entry. -/
theorem from_bank (entry : Entry s) (out : UpperDecode.Output .three s r)
    (hr : r < newNX 3) (shape : Shape lf) (bank : Loaded s (Retained.selectedLeaf s) lf) :
    ∃ t, Run s t lf (digits r) := by
  have d := Decoded.of_output out hr
  exact run entry d shape (bank.source d)

/-- Connect the output records also to the earlier live register values. -/
theorem Run.revealed (a : Run s t lf ds) (d : Decoded s ds) (shape : Shape lf)
    (src : Source s lf ds) (marks : Retained.Range h u v 0 389340 n)
    (kept : Retained.SelectionsKept v s) (hf : Retained.selectedLeaf s < 412) :
    Retained.Revealed h u v n s t := by
  apply Retained.copied marks kept hf
  intro i hi
  rw [src.value d shape hi]
  exact a.done.records.written i hi

#print axioms Run.eval
#print axioms Run.sim
#print axioms run
#print axioms from_bank
#print axioms Run.revealed
end Alias29.U2752.Signer.HT3Disclose
