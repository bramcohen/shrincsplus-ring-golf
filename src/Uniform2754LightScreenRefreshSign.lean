import Uniform2754LightScreenPathRest

/-! UNTESTED. `OnPath` against the live hash of the refreshed key, with the signer premise stated directly for that hash.

`onPath_physical_direct` runs the induction on the session once, against `h' = liveHash (refreshed x r) fib T v y`, with the physical environment fixed at the base table `G0 = table (patched x v y)`.
A coin step is free; a framed hash query is the fibre answer on both sides (`rawReply`); an unframed one is `G0 j`, which is `h' j` by `otherReply` and `mergeH_eq_live_refreshed`, given only the reached
avoidance clause of `Local.Avoid`; a signing query asks `law`, that the fixed signer at `opening d r T m` returns `answerAt h' sk m`, the answer under the refreshed live hash itself. No equality of that answer
with the answer under the unrefreshed hash is used or assumed, and no avoidance of `secretAt` by the signer. The invariant `Inv` is kept by the signer as in `onPath_physical`. -/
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

/-- UNTESTED. `OnPath` of the fixed physical environment against the live hash of the refreshed key, by direct induction. -/
theorem onPath_physical_direct {D : Finset Query} {S : Type} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans)
    (tp : Coins) (sign : S → Message → Option (Salt × Answer) → Option Sig × S) (d : Dig) (Inv : S → Prop)
    (law : ∀ s m, Inv s →
      (sign s m (opening d r T m)).1 = answerAt (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 m)
    (keep : ∀ s m, Inv s → Inv (sign s m (opening d r T m)).2) (p : Session) :
    ∀ (i : ℕ) (s : S), Inv s →
      Local.Avoid (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
        (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T (fun _ => True) p i s →
      Local.OnPath (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
        (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s := by
  -- `physicalEnv` is exposed as a constructor (`e`) and its `frame` field is abstracted to `fr`.
  -- Otherwise checking `(physicalEnv …).frame j` against `frame j` unfolds `frame` first
  -- (elaborator: maximum recursion depth; kernel, with `frame` irreducible: excessive memory).
  have e : physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign =
      ⟨tp, frame, fun s r m o => (fib ((r,m),o),s), fun s q => ((table ((search (factory sites roots cb)).patched x.1 v y)) q, s), sign, signatureSalt⟩ := rfl
  rw [e]
  suffices main : ∀ fr : Query → Option (Salt × Message), fr = frame →
      ∀ (p : Session) (i : ℕ) (s : S), Inv s →
        Local.Avoid ⟨tp, fr, fun s r m o => (fib ((r,m),o),s), fun s q => ((table ((search (factory sites roots cb)).patched x.1 v y)) q, s), sign, signatureSalt⟩ (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T (fun _ => True) p i s →
        Local.OnPath ⟨tp, fr, fun s r m o => (fib ((r,m),o),s), fun s q => ((table ((search (factory sites roots cb)).patched x.1 v y)) q, s), sign, signatureSalt⟩ (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s from main frame rfl p
  intro fr hfr p
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i s _ _
    simp only [Local.OnPath, OracleComp.construct_pure]
  | query_bind q f ih =>
    intro i s hS hav
    rcases q with (n|j)|m
    · unfold Local.OnPath Local.Avoid at *
      rw [OracleComp.construct_query_bind] at *
      exact ih _ _ _ hS hav
    · unfold Local.OnPath Local.Avoid at *
      rw [OracleComp.construct_query_bind] at *
      obtain ⟨c,a⟩ := hav
      change fr j = none → ∀ m, j ≠ secretAt x.1.1 m at c
      change (match fr j with
        | some (x', m) => _
        | none => _) at a
      change (match fr j with
        | some (x', m) => _
        | none => _)
      rcases hf : fr j with _ | ⟨key,m⟩
      · rw [hf] at a
        have hf' : frame j = none := hfr ▸ hf
        have c' : frame j = none → ∀ m, j ≠ secretAt x.1.1 m := hfr ▸ c
        exact ⟨(otherReply _ fib T j hf').symm.trans
          (mergeH_eq_live_refreshed sites roots cb ok x r fib T v y j c'), ih _ _ _ hS a⟩
      · rw [hf] at a
        have hf' : frame j = some (key,m) := hfr ▸ hf
        refine ⟨?_, ih _ _ _ hS a⟩
        unfold liveHash
        exact (rawReply _ fib T j hf').symm
    · unfold Local.OnPath Local.Avoid at *
      rw [OracleComp.construct_query_bind] at *
      obtain ⟨_,a⟩ := hav
      exact ⟨law s m hS, ih _ _ _ (keep s m hS) a⟩

#print axioms onPath_physical_direct
end
end Short2755.Primary.RootGame.Alias29.External.Projection
