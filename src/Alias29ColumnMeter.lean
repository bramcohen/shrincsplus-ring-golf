import Alias29ColumnDice
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
variable (h : Hash) (tp : Coins) {α β : Type}
def meter : OracleComp World α → ℕ → ℕ → α × ℕ × ℕ :=
  OracleComp.construct (fun a u i => (a,u,i)) fun q _ next u i =>
    match q, next with
    | .inl n, next => next (coin tp i n) u (i+1)
    | .inr q, next => next (h q) (u+1) i

theorem metered (p : OracleComp World α) (u i : ℕ) :
    execute h tp (count p u) i = ((meter h tp p u i).1,(meter h tp p u i).2.1) := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => rfl
  | query_bind q k ih =>
    cases q with
    | inl n => exact ih (coin tp i n) u (i+1)
    | inr q => exact ih (h q) (u+1) i

theorem meter_bind (p : OracleComp World α) (k : α → OracleComp World β) (u i : ℕ) :
    meter h tp (p >>= k) u i =
      meter h tp (k (meter h tp p u i).1) (meter h tp p u i).2.1 (meter h tp p u i).2.2 := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => rw [pure_bind]; rfl
  | query_bind q f ih =>
    rw [bind_assoc]
    cases q with
    | inl n => exact ih (coin tp i n) u (i+1)
    | inr q => exact ih (h q) (u+1) i

theorem meter_hash (p : OracleComp HashSpec α) (u i : ℕ) :
    meter h tp (liftM p) u i = (evalWithAnswerFn h p,u+calls h p,i) := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure => rfl
  | query_bind q k ih =>
    rw [liftM_bind, evalWithAnswerFn_bind]
    change meter h tp (liftM (k (h q))) (u+1) i =
      (evalWithAnswerFn h (k (h q)),u+(1+calls h (k (h q))),i)
    rw [ih,Nat.add_assoc]
#print axioms meter_hash
#print axioms metered
#print axioms meter_bind
end
end Short2755.Primary.RootGame.Alias29.External.Projection
