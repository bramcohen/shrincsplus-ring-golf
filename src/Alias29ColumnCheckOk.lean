import Alias29ColumnOutcome

namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 130000
set_option maxRecDepth 1700
set_option exponentiation.threshold 10000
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
