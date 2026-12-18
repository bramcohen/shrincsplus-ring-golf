import Alias29ColumnLocalSteps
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
namespace Local
variable (min : ∀ m, 1 ≤ usedAt h sk m)
attribute [local irreducible] OnPath
include min in
theorem lockstep (p : Session) (v : Submit) (u i q L : ℕ) (s : S) (c : View)
    (ok : TInv d r T c) (rel : OnPath w h sk d r T p i s)
    (done : (scripted h w.coins sk p u i).1.1 = some v)
    (enough : (scripted h w.coins sk p u i).2.1 < u + q)
    (length : (scripted h w.coins sk p u i).1.2.length ≤ L) :
    Escort w h sk d r T v (scripted h w.coins sk p u i).1.2 c (during w d r T p i s q L c) := by
  induction p using OracleComp.inductionOn generalizing u i q L s c with
  | pure x =>
    change x = some v at done
    subst x
    change u < u + q at enough
    cases q with
    | zero => omega
    | succ q =>
      obtain ⟨_,i,e,j⟩ := askHash_ok d r T (w.salt v.signature) v.message c ok
      exact ⟨fun m x t => Or.inl (e _ _ t),j,i⟩
  | query_bind j f ih =>
    rcases j with (n|j)|m
    · rw [sc_coin] at done enough length ⊢
      rw [coin_path] at rel
      exact ih (coin w.coins i n) u (i+1) q L s c ok rel done enough length
    · rw [sc_hash] at done enough length ⊢
      have cost := length_le h sk w.coins (u+1) i min (f (h j))
      cases q with
      | zero => omega
      | succ q =>
        cases e : w.frame j with
        | none =>
          rw [out_path w h sk d r T i s j f e] at rel
          rw [afterOutside w h d r T j f i s q L c e rel.1]
          exact ih (h j) (u+1) i q L _ c ok rel.2 done (by omega) length
        | some z =>
          obtain ⟨x,m⟩ := z
          rw [hash_path w h sk d r T i s j f x m e] at rel
          rw [afterDigest w h d r T j x m f i s q L c ok e rel.1]
          obtain ⟨_,j',e',_⟩ := askHash_ok d r T x m c ok
          apply Escort.hash _ e'
          exact ih (h j) (u+1) i q L _ _ j' rel.2 done (by omega) length
    · rw [sc_sign] at done enough length ⊢
      simp only [put,paste,List.singleton_append,List.length_cons] at done enough length ⊢
      have cost := length_le h sk w.coins (u+usedAt h sk m) i min (f (answerAt h sk m))
      rw [sign_path] at rel
      have one := min m
      cases q with
      | zero => omega
      | succ q =>
        cases L with
        | zero => omega
        | succ L =>
          rw [afterSign w h sk d r T m f i s q L c ok rel.1]
          obtain ⟨_,j',e'⟩ := askSign_ok d r T m c ok
          apply Escort.sign _ m e'
          exact ih (answerAt h sk m) (u+usedAt h sk m) i q L _ _ j' rel.2 done (by omega) (by omega)
#print axioms lockstep
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
