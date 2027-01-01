import SignLogCapIssueBoot2752
import VerificationFixedHash

/-! Keep the successful stop of a closed segment and the prefix to its state.
See SignLogCapIssueRows2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog.History (im)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {h : Hash} {z s : MachineState} {b o : Nat} {P Q : MachineState → Prop}

theorem Arrived.request (past : Arrived z h s)
    (op : Issued.QueryAt im (hashInput s) s) :
    Arrived z h (writeHash s (h (hashInput s))) := by
  refine past.bind ?_
  rintro _ rfl
  exact .hash op (.next rfl)

theorem closed_path (run : Segment im (fun _ => False) s b o) (past : Arrived z h s)
    (hit : ∀ t, Arrived z h t → Issued.Halt im t → Issued.Path h im True Q t) :
    Issued.Path h im True Q s := by
  induction run with
  | next bad => exact False.elim bad
  | miss op => exact .miss trivial op
  | fault op ne bad => exact .fault trivial op ne bad
  | @stop t op bad =>
    by_cases ok : t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64
    · exact hit t past ⟨op,ok.1,ok.2⟩
    · exact .stop trivial op bad (fun mode code => ok ⟨mode,code⟩)
  | steps step _ ih => exact .steps step (ih (past.advance step))
  | @hash t _ _ op mode valid _ ih =>
    have ask : Issued.QueryAt im (hashInput t) t := ⟨op,mode,valid,rfl⟩
    exact .hash ask (ih _ (past.request ask))
  | weaken _ _ _ ih => exact ih past

theorem fixed_path (run : FixedSegment im h P s b o) (past : Arrived z h s)
    (go : ∀ t, Arrived z h t → P t → Issued.Path h im True Q t)
    (hit : ∀ t, Arrived z h t → Issued.Halt im t → Issued.Path h im True Q t) :
    Issued.Path h im True Q s := by
  induction run with
  | next hp => exact go _ past hp
  | closed path => exact closed_path path past hit
  | steps step _ ih => exact .steps step (ih (past.advance step))
  | @hash t _ _ op mode valid _ ih =>
    have ask : Issued.QueryAt im (hashInput t) t := ⟨op,mode,valid,rfl⟩
    exact .hash ask (ih (past.request ask))
  | weaken _ _ _ ih => exact ih past

def Reaches (s : MachineState) (h : Hash) (P : MachineState → Prop) :=
  ∃ t, Arrived s h t ∧ P t

theorem first_cut (run : FixedSegment im h P s b o)
    (go : ∀ t, Arrived s h t → P t → Issued.Path h im True Q t)
    (hit : ¬ Reaches s h P → ∀ t, Arrived s h t → Issued.Halt im t →
      Issued.Path h im True Q t) : Issued.Path h im True Q s := by
  by_cases found : Reaches s h P
  · obtain ⟨t,past,ok⟩ := found
    exact past.continueWith (go t past ok)
  · exact fixed_path run (Issued.Path.next rfl) go (hit found)

#print axioms closed_path
#print axioms fixed_path
#print axioms first_cut
end Alias29.U2752.SignerLog.CapIssue
