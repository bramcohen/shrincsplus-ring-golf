import SignLogCapInstalled2752
import SignLogCapVisit2752
import SignLogCapRows2752
import SignLogCapSubmission2752

/-! See docs/reduction/SignLogCapAssembly2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (sub image)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def Assembly (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  let entry := initialState sub .sign x
  ∃ (tree : MachineState) (mark : Mark),
    FixedSegment image h (Ready entry tree h mark 0 0) entry 609052 4289040586 ∧
    ∀ i j t, Pay entry tree h mark i j t →
      Rows image h (Cut (Ready entry tree h mark) (i+1) (j+1)) t

theorem Assembly.local_run {h : Hash} {x : ShrincsGolf.Input sub.sizes .sign}
    (a : Assembly h x) (w : Windows image) : Local sub h x := by
  obtain ⟨tree,mark,start,rows⟩ := a
  exact local_of_rows (s := sub) (x := x)
    (ready := Ready (initialState sub .sign x) tree h mark)
    (pay := Pay (initialState sub .sign x) tree h mark)
    start (fun _ _ _ r => Ready.active r) (fun _ _ _ p => Pay.active p)
    (fun _ _ _ r => scan w.back r) rows (reject w.exit h)

theorem assembled {A : Type} (key : KeyEvidence images2752 A)
    (sign : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Assembly h x) : sub.Termination :=
  evidence_termination key fun h x => (sign h x).local_run installed

#print axioms Assembly.local_run
#print axioms assembled
end Alias29.U2752.LogCap
