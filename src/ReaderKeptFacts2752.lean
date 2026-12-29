import ReaderIssueTape2752
import Alias29ColumnCheckOk

/-! ReaderIssueMachine2752.md. A retained win supplies the key generation
output, the attempted verification and its actual log on the fixed tape.
Honest verification of every issuance is not used here. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.InstallGame (after wins)
open Short2755.Primary.RootGame.Alias29.External.Projection
  (Coins meter metered meter_bind meter_hash meter_return check_ok)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (h : Hash) (tp : Coins)

def readerActed (adv : Adversary sz) (pk : PublicKey) :=
  meter h tp (Alias29.Contest.interact pg sk adv pk) (calls h (pg .keygen sk)) 0

def readerClosed (Q : ℕ) (pk : PublicKey)
    (x : (Option (Forgery sz) × SigningLog sz) × ℕ × ℕ) : Prop :=
  ∃ v, x.1.1 = some v ∧ x.1.2.WithinLifetime ∧
    ¬ x.1.2.Contains v.message v.signature ∧
    (evalWithAnswerFn h (pg .verify (v.message, pk, v.signature))).isSome = true ∧
    x.2.1 + calls h (pg .verify (v.message, pk, v.signature)) ≤ Q

private def finishReader (pk : PublicKey)
    (x : Option (Forgery sz) × SigningLog sz) : OracleComp World Bool := do
  let some v := x.1 | return false
  let forged ← liftM (checkForgery pg pk x.2 v)
  return decide x.2.WithinLifetime && forged

private theorem finishReader_ok (Q : ℕ) (pk : PublicKey)
    (x : (Option (Forgery sz) × SigningLog sz) × ℕ × ℕ)
    (ok : (meter h tp (finishReader pg pk x.1) x.2.1 x.2.2).1 = true ∧
      (meter h tp (finishReader pg pk x.1) x.2.1 x.2.2).2.1 ≤ Q) :
    readerClosed pg h Q pk x := by
  rcases x with ⟨⟨_|v, log⟩, u, i⟩
  · simp only [finishReader, meter_return, Bool.false_eq_true, false_and] at ok
  exact ⟨v, rfl, check_ok pg h tp pk v log u i Q ok⟩

theorem keptWin_facts (s : Submission) (adv : Adversary s.sizes) (Q : ℕ)
    (lost : SecretKey → OracleComp HashSpec Bool)
    (w : keptWin s adv Q lost sk h tp) :
    evalWithAnswerFn h (lost sk) = false ∧
    (∀ m, (evalWithAnswerFn h (machinePrograms s .sign (sk, m))).isSome = true) ∧
    ∃ pk, evalWithAnswerFn h (machinePrograms s .keygen sk) = some pk ∧
      readerClosed (machinePrograms s) h Q pk (readerActed (machinePrograms s) sk h tp adv pk) := by
  refine ⟨w.1.1, ?_, ?_⟩
  · intro m
    simp only [machinePrograms, evalWithAnswerFn_map]
    exact w.1.2 m
  have ok := w.2
  unfold wins after at ok
  rw [metered, meter_bind, meter_hash] at ok
  cases kg : evalWithAnswerFn h (machinePrograms s .keygen sk) with
  | none =>
    rw [kg] at ok
    exact False.elim (Bool.false_ne_true ok.1)
  | some pk =>
    refine ⟨pk, rfl, ?_⟩
    rw [kg] at ok
    simp only [Nat.zero_add] at ok
    let p := Alias29.Contest.interact (machinePrograms s) sk adv pk
    let u := calls h (machinePrograms s .keygen sk)
    change (meter h tp (p >>= finishReader (machinePrograms s) pk) u 0).1 = true ∧
      (meter h tp (p >>= finishReader (machinePrograms s) pk) u 0).2.1 ≤ Q at ok
    rw [meter_bind] at ok
    exact finishReader_ok (machinePrograms s) h tp Q pk _ ok

#print axioms keptWin_facts
end
end Uniform2752.Machine
