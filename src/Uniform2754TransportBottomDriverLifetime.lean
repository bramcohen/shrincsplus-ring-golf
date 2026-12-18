import Uniform2754TransportBottomDriverExact
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins meter meter_bind meter_hash metered execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
    (adv : Adversary sz) (pk : PublicKey)

abbrev Play (sz : Sizes) := OracleComp (Interface sz) (Option (Forgery sz))
def restrict : Play sz → ℕ → Play sz :=
  OracleComp.construct (fun a _ => pure a) fun q _ next L =>
    match q,next with
    | .inl a,next => (Interface sz).query (.inl a) >>= fun v => next v L
    | .inr m,next => match L with
      | 0 => pure none
      | l+1 => (Interface sz).query (.inr m) >>= fun v => next v l

def limited : Adversary sz := fun key => restrict (adv key) LIFETIME

theorem restrict_eval (p : Play sz) (u i L : ℕ)
    (ok : (replay pg h tp sk p u i).1.2.length ≤ L) :
    replay pg h tp sk (restrict p L) u i = replay pg h tp sk p u i := by
  induction p using OracleComp.inductionOn generalizing u i L with
  | pure => rfl
  | query_bind q k ih =>
    simp only [replay,restrict,OracleComp.construct_query_bind] at ih ok ⊢
    cases q with
    | inl q =>
      cases q with
      | inl n =>
        simp only [reply,List.nil_append,OracleComp.construct_query_bind] at ih ok ⊢
        rw [ih _ _ _ L ok]
      | inr j =>
        simp only [reply,List.nil_append,OracleComp.construct_query_bind] at ih ok ⊢
        rw [ih _ _ _ L ok]
    | inr m =>
      simp only [reply,List.length_append,List.length_cons,List.length_nil] at ok
      cases L with
      | zero => omega
      | succ L =>
        simp only [reply,OracleComp.construct_query_bind] at ih ⊢
        rw [ih (evalWithAnswerFn h (pg .sign (sk,m))) (u+calls h (pg .sign (sk,m))) i L (by omega)]

#print axioms restrict_eval
end
end Uniform2754.Compiler
