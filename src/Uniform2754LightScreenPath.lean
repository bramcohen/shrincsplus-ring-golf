import Uniform2754LightScreenPhysical

/-! UNTESTED. Moving `OnPath` to another hash along the queries a session reaches.

`Local.OnPath w h ...` compares the environment `w` with the hash `h` at each step. `Local.Agree w h h' ...` follows the same run of the session and asks, at each hash query `j` that the run
reaches, that `h j = h' j`, and at each signing query `m` that `answerAt h sk m = answerAt h' sk m`; nothing is asked about queries the run does not reach. Then `OnPath` for `h` gives `OnPath`
for `h'` (`onPath_of_agree`). With `w = physicalEnv G fib tp sign` and `h = mergeH G fib T` (`onPath_physical`), this keeps the environment fixed while the hash changes, for instance to the
live hash of a refreshed key: the agreement needed is only at reached queries, in particular reached unframed queries other than `secretAt`, and the signing agreement is separate.
No global avoidance of the secret addresses and no bound on the mass of draws where the run reaches one is claimed. -/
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
variable {S : Type} (w : Env S) (h h' : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local

/-- UNTESTED. The two hashes agree at every hash query the run reaches and the two signing answers agree at every signing query it reaches. -/
def Agree : Session → Nat → S → Prop :=
  OracleComp.construct (fun _ _ _ => True) fun q _ next i s =>
    match q, next with
    | .inl (.inl n),next => next (coin w.coins i n) (i+1) s
    | .inl (.inr j),next =>
      match w.frame j with
      | some (x,m) => h j = h' j ∧ next (h j) i (w.fiber s x m (T (x,m))).2
      | none => h j = h' j ∧ next (h j) i (w.other s j).2
    | .inr m,next =>
      answerAt h sk m = answerAt h' sk m ∧ next (answerAt h sk m) i (w.signed s m (opening d r T m)).2

/-- UNTESTED. `OnPath` moves from `h` to `h'` along the reached queries. -/
theorem onPath_of_agree (p : Session) :
    ∀ (i : ℕ) (s : S), OnPath w h sk d r T p i s → Agree w h h' sk d r T p i s →
      OnPath w h' sk d r T p i s := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro i s _ _
    simp only [OnPath, OracleComp.construct_pure]
  | query_bind q f ih =>
    intro i s hon hag
    rcases q with (n|j)|m
    · unfold OnPath Agree at *
      rw [OracleComp.construct_query_bind] at *
      exact ih _ _ _ hon hag
    · unfold OnPath Agree at *
      rw [OracleComp.construct_query_bind] at *
      rcases hf : w.frame j with _ | ⟨x,m⟩
      · simp only [hf] at hon hag ⊢
        obtain ⟨o1,o2⟩ := hon
        obtain ⟨e1,a2⟩ := hag
        refine ⟨o1.trans e1, ?_⟩
        rw [← e1]
        exact ih _ _ _ o2 a2
      · simp only [hf] at hon hag ⊢
        obtain ⟨o1,o2⟩ := hon
        obtain ⟨e1,a2⟩ := hag
        refine ⟨o1.trans e1, ?_⟩
        rw [← e1]
        exact ih _ _ _ o2 a2
    · unfold OnPath Agree at *
      rw [OracleComp.construct_query_bind] at *
      obtain ⟨o1,o2⟩ := hon
      obtain ⟨e1,a2⟩ := hag
      refine ⟨o1.trans e1, ?_⟩
      rw [← e1]
      exact ih _ _ _ o2 a2

#print axioms onPath_of_agree
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
