import SignLogCapPhysical2752

/-! See docs/reduction/SignLogCapRetain2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.KeyTreeSep (QAll KeyWord not_keyWord_message)
open LogRows (oracleAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
attribute [local semireducible] QAll
attribute [local irreducible] seed index message

variable {D : Finset Query} {sk : SecretKey} {mark : Digest.Mark}
    {p : Digest.Place} {k : Fin 4} {s : MachineState} {u : D → Ans}

private theorem key_eval {α : Type} (h g : Hash)
    (agree : ∀ q, KeyWord q → h q = g q) (x : OracleComp HashSpec α) (ok : QAll KeyWord x) :
    evalWithAnswerFn h x = evalWithAnswerFn g x := by
  induction x using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q next ih =>
    change KeyWord q ∧ ∀ a, QAll KeyWord (next a) at ok
    change evalWithAnswerFn h (next (h q)) = evalWithAnswerFn g (next (g q))
    rw [agree q ok.1]
    exact ih _ (ok.2 _)

theorem marked_paint (good : evalWithAnswerFn (extend D ∅ u) (markedLost sk mark) = false)
    (s : MachineState) (keep : Set D) (locked : LogRows.C s D ⊆ keep) (w : D → Ans) :
    evalWithAnswerFn (extend D ∅ (Refresh.paint keep u w)) (markedLost sk mark) = false := by
  refine Eq.trans (key_eval _ (extend D ∅ u) ?_ _ (marked_words sk mark)) good
  intro q hq
  by_cases mem : q ∈ D
  · have kept : (⟨q,mem⟩ : D) ∈ keep := locked (Or.inl hq)
    simp only [extend,dif_pos mem,Refresh.paint,if_pos kept]
  · simp only [extend,dif_neg mem]

theorem marked_install (good : evalWithAnswerFn (extend D ∅ u) (markedLost sk mark) = false)
    (s : MachineState) (n : ℕ) (tape : Fin (2^25) → Ans) (v : LogRows.R D k.val p → Ans) :
    evalWithAnswerFn (oracleAt (i := k) (p := p) s n u tape v) (markedLost sk mark) = false := by
  refine Eq.trans (key_eval _ (extend D ∅ u) ?_ _ (marked_words sk mark)) good
  intro q hq
  have off : q ∉ Set.range (message s) := by
    rintro ⟨r,rfl⟩
    exact not_keyWord_message s r hq
  have away : LogRows.outside D k p q := by
    intro j e
    exact j.property.2.2 (e.symm ▸ hq)
  exact ((Refresh.prefix_visible (N := 2^25) (by decide) s n
    ((LogRows.place (LogRows.R D k.val p)).install u v,tape)).outside q off).trans
      (LogRows.extend_out u v away)

#print axioms key_eval
#print axioms marked_paint
#print axioms marked_install
end
end Alias29.U2752.SignerLog.Scan.TargetStages
