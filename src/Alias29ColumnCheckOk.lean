import Alias29ColumnHandler
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 130000
set_option maxRecDepth 1700
section
variable (h : Hash) (tp : Coins) (sk : SecretKey) {α β : Type}
open Experiment
variable (a : Player) (Q : ℕ) (pk : PublicKey)
abbrev charge (sk : SecretKey) := calls h (machinePrograms candidate .keygen sk)
def acted := scripted h tp sk (a pk) (charge h sk) 0
def Closed (x : (Option Submit × Log) × ℕ × ℕ) :=
  ∃ v, x.1.1 = some v ∧ x.1.2.WithinLifetime ∧
    ¬ x.1.2.Contains v.message v.signature ∧
    (evalWithAnswerFn h (machinePrograms candidate .verify (v.message,pk,v.signature))).isSome = true ∧
    x.2.1 + calls h (machinePrograms candidate .verify (v.message,pk,v.signature)) ≤ Q

def resolve (x : Option Submit × Log) : OracleComp World Bool := do
  let some v := x.1 | return false
  let forged ← liftM (checkForgery (machinePrograms candidate) pk x.2 v)
  return decide x.2.WithinLifetime && forged


theorem meter_return (v : Bool) (u i : ℕ) : meter h tp (pure v) u i = (v,u,i) := rfl
#print axioms Closed
end

variable {z : Sizes} (p : Programs z) (h : Hash) (tp : Coins) (pk : PublicKey)

theorem check_ok (v : Forgery z) (L : SigningLog z) (u i Q : Nat)
    (ok : let y := meter h tp (do
            let b ← liftM (checkForgery p pk L v)
            pure (decide L.WithinLifetime && b)) u i
          y.1 = true ∧ y.2.1 ≤ Q) :
    L.WithinLifetime ∧ ¬ L.Contains v.message v.signature ∧
      (evalWithAnswerFn h (p .verify (v.message,pk,v.signature))).isSome = true ∧
      u + calls h (p .verify (v.message,pk,v.signature)) ≤ Q := by
  simp only [meter_bind,meter_hash,meter_return] at ok
  simp only [checkForgery,evalWithAnswerFn_bind,evalWithAnswerFn_pure,calls_bind,calls_pure,
    Nat.add_zero,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2.2,ok.1.2.1,ok.2⟩
#print axioms check_ok
end
end Short2755.Primary.RootGame.Alias29.External.Projection
