import Uniform2754LightScreenAvoid

/-! UNTESTED. Reached hash agreement from reached avoidance, signed agreement kept separate.

`Local.Avoid w h sk d r T sg p i s` follows the run of the session `p` exactly as `Local.Agree` does, and asks at each hash query `j` that it reaches only `w.frame j = none -> forall m, j <> secretAt sk m`
(an unframed query that is no secret address), and at each signing query `m` that it reaches only `sg m`, a predicate on messages supplied by the caller. Nothing is asked of queries not reached, and the
signer is not assumed to avoid `secretAt`. `agree_of_avoid` turns it into `Local.Agree` for two hashes `h`, `h'`, given that they agree at every query satisfying the avoidance clause (`hh`) and that the signed
answers agree at every message with `sg` (`hs`). `onPath_physical_avoid` instantiates it for the fixed physical environment against the live hash of the refreshed key, with `hh` from
`mergeH_eq_live_refreshed` (so from `liveHash_off_actual`); the signing clause `hs` is the remaining premise, and the exception is exactly the reached `secretAt`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
-- `Ans`, `siteBook` (`Alias29.Shortage`), `book`, `table` and `search` (`Alias29.Shortage.Final`)
-- are not visible from this namespace; without these opens they were auto-bound implicits and
-- `liveHash sites …` hit the recursion limit. `autoImplicit false` keeps it so.
open _root_.Alias29.Shortage (Ans siteBook)
open _root_.Alias29.Shortage.Final (book table search)
set_option autoImplicit false
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000
open Alias29.Shortage.Replay

variable {S : Type} (w : Env S) (h h' : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local

/-- UNTESTED. Along the run, every reached hash query is an unframed non-secret query when unframed, and every reached signing query satisfies `sg`. -/
def Avoid (sg : Message → Prop) : Session → Nat → S → Prop :=
  OracleComp.construct (fun _ _ _ => True) fun q _ next i s =>
    match q, next with
    | .inl (.inl n),next => next (coin w.coins i n) (i+1) s
    | .inl (.inr j),next =>
      (w.frame j = none → ∀ m, j ≠ secretAt sk m) ∧
      match w.frame j with
      | some (x,m) => next (h j) i (w.fiber s x m (T (x,m))).2
      | none => next (h j) i (w.other s j).2
    | .inr m,next => sg m ∧ next (answerAt h sk m) i (w.signed s m (opening d r T m)).2

/-- UNTESTED. Reached avoidance gives reached agreement, given agreement of the two hashes under the avoidance clause and of the signed answers under `sg`. -/
theorem agree_of_avoid (sg : Message → Prop)
    (hh : ∀ j, (w.frame j = none → ∀ m, j ≠ secretAt sk m) → h j = h' j)
    (hs : ∀ m, sg m → answerAt h sk m = answerAt h' sk m) (p : Session) :
    ∀ (i : ℕ) (s : S), Avoid w h sk d r T sg p i s → Agree w h h' sk d r T p i s := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro i s _
    simp only [Agree, OracleComp.construct_pure]
  | query_bind q f ih =>
    intro i s hav
    rcases q with (n|j)|m
    · unfold Avoid Agree at *
      rw [OracleComp.construct_query_bind] at *
      exact ih _ _ _ hav
    · unfold Avoid Agree at *
      rw [OracleComp.construct_query_bind] at *
      obtain ⟨c,a⟩ := hav
      rcases hf : w.frame j with _ | ⟨x,m⟩
      · simp only [hf] at a ⊢
        exact ⟨hh j c, ih _ _ _ a⟩
      · simp only [hf] at a ⊢
        exact ⟨hh j c, ih _ _ _ a⟩
    · unfold Avoid Agree at *
      rw [OracleComp.construct_query_bind] at *
      obtain ⟨c,a⟩ := hav
      exact ⟨hs m c, ih _ _ _ a⟩

end Local

-- `frame` is irreducible here: the avoidance clause `c` is stated with `(physicalEnv …).frame j`, and
-- checking it against the `frame j` of `mergeH_eq_live_refreshed` otherwise unfolds `frame` first
-- (maximum recursion depth) instead of the `physicalEnv` projection.
attribute [local irreducible] frame in
/-- UNTESTED. `OnPath` of the fixed physical environment against the live hash of the refreshed key from reached avoidance; the signed answers are a separate premise. -/
theorem onPath_physical_avoid {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans)
    (tp : Coins) (sign : S → Message → Option (Salt × Answer) → Option Sig × S) (d : Dig) (Inv : S → Prop)
    (law : ∀ s m, Inv s →
      (sign s m (opening d r T m)).1 = answerAt (mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T) x.1.1 m)
    (keep : ∀ s m, Inv s → Inv (sign s m (opening d r T m)).2)
    (sg : Message → Prop)
    (hs : ∀ m, sg m → answerAt (mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T) x.1.1 m =
      answerAt (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 m)
    (p : Session) (i : ℕ) (s : S) (hS : Inv s)
    (hav : Local.Avoid (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
      (mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T) x.1.1 d r T sg p i s) :
    Local.OnPath (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
      (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s :=
  onPath_physical_refreshed sites roots cb ok x r fib T v y tp sign d Inv law keep p i s hS
    (Local.agree_of_avoid _ _ _ x.1.1 d r T sg
      (fun j c => mergeH_eq_live_refreshed sites roots cb ok x r fib T v y j c) hs p i s hav)

#print axioms Local.agree_of_avoid
#print axioms onPath_physical_avoid
end
end Short2755.Primary.RootGame.Alias29.External.Projection
