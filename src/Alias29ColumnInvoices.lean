import Alias29ColumnScript
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
variable (tp : Coins) (u i : ℕ)
theorem length_le (min : ∀ m, 1 ≤ usedAt h sk m) (p : Session) :
    u + (scripted h tp sk p u i).1.2.length ≤ (scripted h tp sk p u i).2.1 := by
  induction p using OracleComp.inductionOn generalizing u i with
  | pure => simp only [scripted,OracleComp.construct_pure,List.length_nil,Nat.add_zero,le_refl]
  | query_bind q f ih =>
    rcases q with (n|j)|m
    · rw [sc_coin]
      exact ih _ _ _
    · rw [sc_hash]
      exact (Nat.add_le_add_right (Nat.le_succ u) _).trans (ih _ _ _)
    · rw [sc_sign]
      simp only [put,paste,List.singleton_append,List.length_cons]
      have z := ih (answerAt h sk m) (u+usedAt h sk m) i
      have f := min m
      omega
#print axioms length_le
end
end Short2755.Primary.RootGame.Alias29.External.Projection
