import HT3CoeffWalk
import HT3Disclose2752

/-! The signer's tree call through the 412 HT3 leaves, their ideal
retained marks and the triple list supplied to the next stage. -/

namespace Alias29.U2752.Signer.HT3Coeff
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
open LeafAll (digits limbs prologue)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open Alias29.Images.Tree (seed128)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 open3_index)

variable {s t u : MachineState} {sk : SecretKey} {h : Hash} {f r : Nat}
  {S : OpenScan} {a : Top.Top2752 S.toScan} {p : Uniform2752.Digest.Place} {o : Opened}

/-- State at PC 0x583c, after setting up the first packet following the leaf loop. -/
structure Built (h : Hash) (sk : SecretKey) (s t : MachineState) : Prop where
  runs : Runs .sign h s t 31165296 88986561 380723
  ports : LeafAll.AtPorts .sign h (seed128 sk) (s.getReg .x1) (s.getReg .x2) t
  stores : Retained.Range h s t 0 389340 31165296
  outputs : ∀ f < 412, Output t f ((evalWithAnswerFn h (Top.leaves sk)).getD f [])

/-- No assumptions on the answer array, coefficients, chain registers
or leaf values. The setup takes its seed from the actual key buffer. -/
theorem signer (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) : ∃ t, Built h sk s t := by
  obtain ⟨t,path,ports,stores⟩ := Retained.signer pc zero key h
  refine ⟨t,path,ports,stores,?_⟩
  intro f hf
  rw [leaf_eq _ _ hf]
  exact at_ports ports hf

theorem triple_get {ls : List Top.Leaf} (lt : f < ls.length)
    (triple : HT3Marks.Triple t f (Top.triple (ls.getD f []))) :
    HT3Marks.Triple t f ((Top.triples ls).getD f (0,0,0)) := by
  rw [List.getD_eq_getElem _ _ lt] at triple
  rw [Top.triples,List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),List.getElem_map]
  exact triple

/-- The triples, in exactly the order handed to the ideal scan. -/
theorem Built.triples (a : Built h sk s t) (hf : f < 412) :
    HT3Marks.Triple t f
      ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD f (0,0,0)) := by
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by
    rw [(Top.leaves_shape h sk).1]
    exact hf
  exact triple_get lt (a.outputs f hf).triple

theorem Built.opened (built : Built h sk s t)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) : Output t o.index o.leaf := by
  rw [opened_eq cache opened]
  exact at_ports built.ports (open3_index _ _ _ opened).2.1

/-- The intervening scan still owes the entry facts and preservation
of the 22 selected records. The marks and their provenance follow
from the actual tree call. -/
theorem Built.disclose (built : Built h sk s t)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) (ready : HT3Disclose.Ready u o r)
    (kept : Retained.SelectionsKept t u) :
    ∃ v, HT3Disclose.Run u v o.leaf (HT3Disclose.digits r) ∧
      Retained.Revealed h s t 31165296 u v := by
  have entry := ready.entry opened
  have d := HT3Disclose.Decoded.of_output ready.output ready.rank
  have shape := HT3Disclose.Shape.cached cache opened
  have bank := (built.opened cache opened).bank
  rw [← ready.index] at bank
  have src := bank.selected kept d
  obtain ⟨v,run⟩ := HT3Disclose.run entry d shape src
  exact ⟨v,run,run.revealed d shape src built.stores kept entry.bound⟩

#print axioms signer
#print axioms triple_get
#print axioms Built.triples
#print axioms Built.opened
#print axioms Built.disclose
end Alias29.U2752.Signer.HT3Coeff
