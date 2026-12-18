import Alias29ColumnLocalAction
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 62000
set_option maxRecDepth 700
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local
variable (i : ℕ) (s : S)
theorem coin_path (n : ℕ) (f : Fin (n+1) → Session) :
    OnPath w h sk d r T (FSpec.query (.inl (.inl n)) >>= f) i s =
    OnPath w h sk d r T (f (coin w.coins i n)) (i+1) s := by
  unfold OnPath;rw [OracleComp.construct_query_bind]
theorem hash_path (j : Query) (f : BitVec 256 → Session) (x : Salt) (m : Message) (e : w.frame j = some (x,m)) :
    OnPath w h sk d r T (FSpec.query (.inl (.inr j)) >>= f) i s =
    ((w.fiber s x m (T (x,m))).1 = h j ∧ OnPath w h sk d r T (f (h j)) i (w.fiber s x m (T (x,m))).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind];simp only [e]
theorem out_path (j : Query) (f : BitVec 256 → Session) (e : w.frame j = none) :
    OnPath w h sk d r T (FSpec.query (.inl (.inr j)) >>= f) i s =
    ((w.other s j).1 = h j ∧ OnPath w h sk d r T (f (h j)) i (w.other s j).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind];simp only [e]
theorem sign_path (m : Message) (f : Option Sig → Session) :
    OnPath w h sk d r T (FSpec.query (.inr m) >>= f) i s =
    ((w.signed s m (opening d r T m)).1 = answerAt h sk m ∧
      OnPath w h sk d r T (f (answerAt h sk m)) i (w.signed s m (opening d r T m)).2) := by
  unfold OnPath;rw [OracleComp.construct_query_bind]
#print axioms sign_path
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
