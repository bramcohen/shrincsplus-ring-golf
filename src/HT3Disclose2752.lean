import HT3DiscloseRun
import SignGateTrace

/-! Bridge a cached, opened HT3 leaf and the upper decoder to the
signer's zero-HASH disclosure. -/

namespace Alias29.U2752.Signer.HT3Disclose
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (NodeRegs)
open Alias29.U2752.Top (Leaf Top2752)
open Uniform2752.Visit.HT3 (disclose3 disclose3M disclose3M_calls Opened OpenScan open3 open3_index)
open Uniform2752.CountScreen (newNX)
open Uniform2752.Asked (calls)
open Scan
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {s t u v : MachineState} {n r f : Nat} {h : Hash}
  {lf : Leaf} {ds : List Nat}
  {S : OpenScan} {a : Top2752 S.toScan} {sk : SecretKey}
  {p : Uniform2752.Digest.Place} {o : Opened}

/-- Both the value and the query list come from the ideal program. -/
theorem Run.trace (a : Run s t lf ds) (h : Hash) :
    TFixed image h (fun u => Done s u ds (evalWithAnswerFn h (disclose3M lf ds)))
      s (calls h (disclose3M lf ds)) 0 566 := by
  rw [disclose3M_calls]
  exact .steps a.steps (.next a.done)

theorem Run.piece (a : Run s t lf ds) (h : Hash) :
    PaidSign.Piece image h (fun u => Done s u ds (disclose3 lf ds)) s 0 :=
  ⟨566,(a.trace h).toFixed⟩

/-- The earlier chain proof need only give the live values at the 22
steps used in this opening. No premise here concerns the output area. -/
def SelectedLabels (h : Hash) (u v : MachineState) (n f : Nat)
    (lf : Leaf) (ds : List Nat) : Prop :=
  ∀ i < 22, ∀ w, Retained.Visit h u v n f i (step ds i) w →
    NodeRegs w .x13 .x14 .x15 ((lf.getD i []).getD (step ds i) 0)

theorem Labels.selected (labels : Labels h u v n f lf) (d : Decoded s ds) :
    SelectedLabels h u v n f lf ds := by
  intro i hi
  have := d.valid hi
  exact labels i hi _ (by omega)

theorem Source.of_marks (marks : Retained.Range h u v 0 389340 n)
    (kept : Retained.SelectionsKept v s) (hf : Retained.selectedLeaf s < 412)
    (d : Decoded s ds) (labels : SelectedLabels h u v n (Retained.selectedLeaf s) lf ds) :
    Source s lf ds := by
  intro i hi
  obtain ⟨w,visit,value⟩ := Retained.selected marks kept hf hi
  rw [Retained.read_eq, d.step_eq hi] at value
  rw [d.step_eq hi] at visit
  exact stored_iff.mpr (value.trans (live_eq (labels i hi w visit)))

/-- The entry facts tying a successful opening and rank to the image. -/
structure Ready (s : MachineState) (o : Opened) (r : Nat) : Prop where
  pc : s.pc = 0x1d68
  base : s.getReg .x2 = 0x18d0
  index : Retained.selectedLeaf s = o.index
  output : UpperDecode.Output .three s r
  rank : r < newNX 3

theorem Ready.entry (ready : Ready s o r) (opened : open3 S a p = some o) : Entry s :=
  ⟨ready.pc,ready.base,ready.index.trans_lt (open3_index _ _ _ opened).2.1⟩

theorem from_cache (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) (ready : Ready s o r)
    (bank : Loaded s o.index o.leaf) :
    ∃ t, Run s t o.leaf (digits r) := by
  rw [← ready.index] at bank
  exact from_bank (ready.entry opened) ready.output ready.rank (Shape.cached cache opened) bank

/-- Alternative with actual mark-store provenance. Only the selected
records are required to survive the intervening code. -/
theorem from_marks (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) (ready : Ready s o r)
    (marks : Retained.Range h u v 0 389340 n) (kept : Retained.SelectionsKept v s)
    (labels : SelectedLabels h u v n o.index o.leaf (digits r)) :
    ∃ t, Run s t o.leaf (digits r) ∧ Retained.Revealed h u v n s t := by
  have entry := ready.entry opened
  have d := Decoded.of_output ready.output ready.rank
  have shape := Shape.cached cache opened
  rw [← ready.index] at labels
  have src := Source.of_marks marks kept entry.bound d labels
  obtain ⟨t,a⟩ := run entry d shape src
  exact ⟨t,a,a.revealed d shape src marks kept entry.bound⟩

#print axioms Run.trace
#print axioms Run.piece
#print axioms from_cache
#print axioms from_marks
end Alias29.U2752.Signer.HT3Disclose
