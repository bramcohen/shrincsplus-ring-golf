import Uniform2754TransportBottomDriverLimitedSafe
import Alias29ColumnStopped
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

def underCap (q : ℕ) : Adversary sz := fun key => restrict (adv key) (min q LIFETIME)

theorem Raw.weaken (t : Raw sz Bool) {l L} (hl : t.Safe l) (le : l ≤ L) : t.Safe L := by
  induction t generalizing l L with
  | done => trivial
  | ask q k ih => exact fun v => ih v (hl v) le
  | sign m k ih =>
    cases l with
    | zero => exact False.elim hl
    | succ l =>
      cases L with
      | zero => omega
      | succ L => exact fun v => ih v (hl v) (by omega)

theorem under_safe (q L : ℕ) (perm : Short2755.Primary.RootGame.Alias29.External.Stopped.permitted q L) :
    (compile pg (underCap adv q) tp pk).Safe L := by
  apply Raw.weaken _ (safe_play pg tp pk (adv pk) (min q LIFETIME) 0 [])
  rcases perm with rfl|⟨rfl,_⟩
  · exact min_le_right _ _
  exact min_le_left _ _

theorem replay_length (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m)))
    (p : Play sz) (u i : ℕ) :
    u + (replay pg h tp sk p u i).1.2.length ≤ (replay pg h tp sk p u i).2.1 := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => exact le_rfl
  | query_bind q k ih =>
    simp only [replay,OracleComp.construct_query_bind] at ih ⊢
    cases q with
    | inl q =>
      cases q with
      | inl n =>
        simp only [reply,List.nil_append] at ih ⊢
        exact ih _ _ _
      | inr j =>
        simp only [reply,List.nil_append] at ih ⊢
        have := ih (h j) (u+1) i
        omega
    | inr m =>
      simp only [reply,List.length_append,List.length_cons,List.length_nil] at ih ⊢
      have := ih (evalWithAnswerFn h (pg .sign (sk,m))) (u+calls h (pg .sign (sk,m))) i
      have := low m
      omega
#print axioms replay_length
end
end Uniform2754.Compiler
