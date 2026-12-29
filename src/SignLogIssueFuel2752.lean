import SignLogScanLink2752
import RetryPrefixLoop2752

/-! The successful branch of the actual loop. No exit assertion is needed
on an abstract exhaustion. See SignLogActualCover2752. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.GiveUp.Phys (selectPhys jobPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan (Invariant Records)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
attribute [local irreducible] SaltWire.index SaltWire.message SaltWire.seed msg

abbrev VisitProgram := Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Unit)

def saltAt (entry : MachineState) (h : Hash) (n : ℕ) :=
  Loop.nonce (Loop.baseOf entry h) (2^25) n

def answerAt (entry : MachineState) (h : Hash) (n : ℕ) :=
  h (SaltWire.index entry h (2^25 - (n+1)))

def WillIssue (entry : MachineState) (h : Hash) (m : Message) (mark : Mark) (V : VisitProgram)
    (n k : ℕ) (fs : Loop.History Place) : Prop :=
  exhausted (RetryPrefix.driver (jobPhys mark V) m entry (2^25) h) n k fs (fun _ => ()) = false

def progress (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : ℕ) (fs : Loop.History Place) (p : Place) (s : MachineState) (b : ℕ) :
    Stage ⊕ Unit → Prop
  | .inr _ => Succeeds image h s b
  | .inl stage => 0 < n → 0 < k → ∃ t st', ExitLink image h s t b ∧
      Live' entry h mark inv n k st' t ∧ st'.1 = (p,stage) :: fs

def PaidProgress (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (V : VisitProgram) (b : ℕ) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    ∀ p, selectPhys mark st.1 (answerAt entry h n) = some p →
      progress entry h mark inv n k st.1 p s b
        (evalWithAnswerFn h (V (saltAt entry h n) (answerAt entry h n) p))

variable {entry s : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k b : ℕ} {st : St} {m : Message} {V : VisitProgram} {fs : Loop.History Place}

theorem WillIssue.positive (ok : WillIssue entry h m mark V n k fs) : 0 < n ∧ 0 < k := by
  cases n <;> cases k <;> simp_all only [WillIssue,exhausted,Bool.true_eq_false,Nat.succ_pos,
    and_self]

theorem WillIssue.next (ok : WillIssue entry h m mark V (n+1) (k+1) fs)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25) :
    match selectPhys mark fs (answerAt entry h n) with
    | none => WillIssue entry h m mark V n (k+1) fs
    | some p =>
      match evalWithAnswerFn h (V (saltAt entry h n) (answerAt entry h n) p) with
      | .inl stage => WillIssue entry h m mark V n k ((p,stage)::fs)
      | .inr _ => True := by
  let d := RetryPrefix.driver (jobPhys mark V) m entry (2^25) h
  change exhausted d (n+1) (k+1) fs (fun _ => ()) = false at ok
  simp only [exhausted] at ok
  have eq : d n k fs () =
      match selectPhys mark fs (answerAt entry h n) with
      | none => Decision.skip fs
      | some p =>
        match evalWithAnswerFn h (V (saltAt entry h n) (answerAt entry h n) p) with
        | .inl stage => Decision.retry ((p,stage)::fs)
        | .inr _ => Decision.issue := by
    change Loop.step (jobPhys mark V) m (Loop.baseOf entry h) (2^25) h n fs = _
    rw [Loop.step,Loop.nonce_index loaded (by decide) h n hn]
    simp only [jobPhys,answerAt,saltAt]
    cases selectPhys mark fs (h (SaltWire.index entry h (2^25 - (n+1)))) with
    | none => rfl
    | some p =>
      dsimp only
      cases evalWithAnswerFn h (V (Loop.nonce (Loop.baseOf entry h) (2^25) n)
        (h (SaltWire.index entry h (2^25 - (n+1)))) p) <;> rfl
  rw [eq] at ok
  cases e : selectPhys mark fs (answerAt entry h n) with
  | none => rw [e] at ok; exact ok
  | some p =>
    rw [e] at ok
    dsimp only at ok ⊢
    cases ev : evalWithAnswerFn h (V (saltAt entry h n) (answerAt entry h n) p) with
    | inl stage => rw [ev] at ok; exact ok
    | inr => trivial

theorem issue_fuel (record : Records inv) (loaded : Loop.Loaded entry m)
    (paid : PaidProgress entry h mark inv V b)
    (live : Live' entry h mark inv n k st s) (ok : WillIssue entry h m mark V n k st.1) :
    Succeeds image h s (396*n + b*k) := by
  induction n generalizing k st s with
  | zero => exact (Nat.lt_irrefl _ ok.positive.1).elim
  | succ n ih =>
    cases k with
    | zero => exact (Nat.lt_irrefl _ ok.positive.2).elim
    | succ k =>
      have tail := ok.next loaded live.1.fuel.2
      cases sel : selectPhys mark st.1 (answerAt entry h n) with
      | none =>
        rw [sel] at tail
        change WillIssue entry h m mark V n (k+1) st.1 at tail
        obtain ⟨t,y,link,again,eq⟩ := skip_link live record sel tail.positive.1
        rw [← eq] at tail
        exact link.success (ih again tail) (by omega)
      | some p =>
        have step := paid n k st s live p sel
        rw [sel] at tail
        dsimp only at tail
        cases ev : evalWithAnswerFn h (V (saltAt entry h n) (answerAt entry h n) p) with
        | inr u =>
          rw [ev] at step
          exact ExitLink.refl.success (show Succeeds image h s b from step)
            (by rw [Nat.mul_succ b]; omega)
        | inl stage =>
          rw [ev] at step tail
          change WillIssue entry h m mark V n k ((p,stage)::st.1) at tail
          obtain ⟨t,y,link,again,eq⟩ := step tail.positive.1 tail.positive.2
          rw [← eq] at tail
          exact link.success (ih again tail) (by rw [Nat.mul_succ b]; omega)

#print axioms WillIssue.positive
#print axioms WillIssue.next
#print axioms issue_fuel
end
end Alias29.U2752.SignerLog.Scan
