import Alias29ColumnLocalAction
import Alias29ColumnEscort

/-! UNTESTED. `Mirrors` gives `Local.OnPath` for every session, by induction on the session. `Mirrors` is stated for all states and all sessions, so the local path
needs no stronger signature premise: each query kind (coin, hash through a frame or outside, signature) is closed by the matching field `framed`, `outside` or
`signed`, and the continuation by the induction hypothesis at the next index and state. -/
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

/-- UNTESTED. Mirrored environments are on the path, for every session, index and state. -/
theorem onPath_of_mirrors (rel : Mirrors w h sk d r T) (p : Session) :
    ∀ (i : ℕ) (s : S), Local.OnPath w h sk d r T p i s := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro i s
    simp only [Local.OnPath, OracleComp.construct_pure]
  | query_bind q f ih =>
    intro i s
    rcases q with (n|j)|m
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      exact ih _ _ _
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      rcases hf : w.frame j with _ | ⟨x,m⟩
      · simp only [hf]
        exact And.intro (rel.outside s j hf) (ih _ _ _)
      · simp only [hf]
        exact And.intro (rel.framed s j x m hf) (ih _ _ _)
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      exact And.intro (rel.signed s m) (ih _ _ _)

#print axioms onPath_of_mirrors
end
end Short2755.Primary.RootGame.Alias29.External.Projection
