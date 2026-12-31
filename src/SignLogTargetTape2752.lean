import SignLogTargetPaid2752
import SignLogTargetMatch2752
import SignLogTargetDomain2752

/-! Remove the message overlay from stage evaluation after selection.
See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Asked (calls)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_pure)
open Uniform2752.Digest (Place Mark)
open Uniform2752.SignRows (Stages)
open Uniform2752.Loop (nonce baseOf Loaded)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local semireducible] QAll
attribute [local irreducible] seed index stream message SaltWire.hide

def offMessage (q : Query) := unpackWord q.2 0 ≠ 3

theorem visit_off (sk : SecretKey) (m : Message) (r : Salt) (a : BitVec 256) (p : Place) :
    QAll offMessage (visit sk m r a p) := by
  have sub (u : Reuse.Mask.Addr) (q : Query) (ok : permitted u q) : offMessage q := ok.1
  rw [compose]
  unfold Stages.compose
  refine qall_bind _ _ _ (mono (sub _) (stage3 sk m r a p)) ?_
  intro x
  split
  · refine qall_bind _ _ _ (mono (sub _) (stage2 sk m r a p _)) ?_
    intro y
    split
    · refine qall_bind _ _ _ (mono (sub _) (stage1 sk m r a p _)) ?_
      intro z
      split
      · exact qall_bind _ _ _ (mono (sub _) (stage0 sk m r a p _)) (fun _ => qall_pure _ _)
      · exact qall_pure _ _
    · exact qall_pure _ _
  · exact qall_pure _ _

theorem outside (s : MachineState) (h : Hash) (n : ℕ) (w : Fin (2^25) → BitVec 256)
    (q : Query) (out : q ∉ Set.range (message s)) :
    overlay s (SaltWire.hide s h) n w q = h q := by
  have no : ¬ ∃ i : Fin (2^25), i.val < 2^25 - n ∧ q = SaltWire.index s (SaltWire.hide s h) i.val := by
    rintro ⟨i,_,e⟩
    rw [SaltWire.index, SaltWire.stream_eq] at e
    exact out ⟨_,e.symm⟩
  rw [overlay, dif_neg no]
  exact (hidden s h).outside q out

theorem off_agree {α : Type} {x : OracleComp HashSpec α} (h g : Hash)
    (agree : ∀ q, offMessage q → g q = h q) (ok : QAll offMessage x) :
    evalWithAnswerFn g x = evalWithAnswerFn h x ∧ Uniform2752.Asked.calls g x = Uniform2752.Asked.calls h x := by
  induction x using OracleComp.inductionOn with
  | pure _ => exact ⟨rfl,rfl⟩
  | query_bind q k ih =>
    change offMessage q ∧ ∀ a, QAll offMessage (k a) at ok
    change evalWithAnswerFn g (k (g q)) = evalWithAnswerFn h (k (h q)) ∧
      q :: Uniform2752.Asked.calls g (k (g q)) = q :: Uniform2752.Asked.calls h (k (h q))
    rw [agree q ok.1]
    obtain ⟨e,t⟩ := ih (h q) (ok.2 _)
    exact ⟨e,congrArg (List.cons q) t⟩

variable {sk : SecretKey} {m : Message} {z v : MachineState} {h : Hash}
  {n : ℕ} {st : St} {a : BitVec 256} {p : Place} {mark : Mark}

theorem overlay_visit (sk : SecretKey) (m : Message) (r : Salt) (a : BitVec 256) (p : Place)
    (s : MachineState) (h : Hash) (n : ℕ) (w : Fin (2^25) → BitVec 256) :
    let g := overlay s (SaltWire.hide s h) n w
    let x := visit sk m r a p
    evalWithAnswerFn g x = evalWithAnswerFn h x ∧ Uniform2752.Asked.calls g x = Uniform2752.Asked.calls h x := by
  refine off_agree _ _ ?_ (visit_off sk m r a p)
  intro q nq
  apply outside
  rintro ⟨b,rfl⟩
  exact nq (BitVec.eq_of_toNat_eq (message_tag s b))

theorem paid_eval (sk : SecretKey) (m : Message) (s : MachineState) (h : Hash)
    (n : ℕ) (st : St) (a : BitVec 256) (p : Place) :
    paidDecision sk m s (SaltWire.hide s h) n st a p =
      fromResult st.1 (Function.update st.2 (Refresh.pos (2^25) n) a) p
        (evalWithAnswerFn h (visit sk m (nonce (baseOf s h) (2^25) n) a p)) := by
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let g := overlay s (SaltWire.hide s h) n w
  have base : baseOf s g = baseOf s h := by
    unfold baseOf g
    rw [outside s h n w (seed s) (Refresh.seed_out s)]
  change fromResult st.1 w p ((S sk m (nonce (baseOf s g) (2^25) n) a).outcome g p) = _
  rw [base, ← Stages.compose_eval, ← compose, (overlay_visit sk m _ a p s h n w).1]

theorem Started.decision (start : Started sk m h v) (load : Uniform2752.Loop.Loaded z m) (T : Tariff)
    (hn : n < 2^25) (k : ℕ) (sel : selectPhys mark st.1 a = some p)
    (ok : Reached h ((program v).S (nonce (baseOf z h) (2^25) n) a) p) :
    (bridgePhys T mark (visit sk m) m z (SaltWire.hide z h)).visit n k st a =
      fromResult st.1 (Function.update st.2 (Refresh.pos (2^25) n) a) p
        (evalWithAnswerFn h ((program v).visit (nonce (baseOf z h) (2^25) n) a p)) := by
  rw [selected_paid sk m load T _ hn k sel, paid_eval, start.visit_eq ok]

end
end Alias29.U2752.SignerLog.Scan.TargetStages
