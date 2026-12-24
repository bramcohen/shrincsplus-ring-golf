import Uniform2754LightScreenLiveOff
import Uniform2754LightScreenPath

/-! UNTESTED. `OnPath` of the fixed physical environment against the live hash of the refreshed key.

The physical environment is fixed at the base table `G0 = table (patched x v y)` of the original key, and `onPath_physical` gives its `OnPath` against `mergeH G0 fib T`. By `onPath_of_agree` this moves
to the live hash of the refreshed key along the queries the session reaches. At a hash query the two hashes agree when the query is framed (both read the same fibre) or unframed and no secret address
(`liveHash_off_actual`): `mergeH_eq_live_refreshed` needs the avoidance only for the query at hand and only when it is unframed. Nothing says that the signer or the player avoids `secretAt`: the
agreement hypothesis `hag` is `Local.Agree`, which asks it only at the queries reached, and asks the signed answers `answerAt` of the two hashes to agree at the signing queries reached; that
signing clause is left to the caller, separately. No global avoidance and no bound on the mass of draws that reach a secret address is claimed. -/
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

/-- UNTESTED. The merged table over the base table of the patched key answers a query as the live hash of the refreshed key, framed queries and unframed non-secret queries. -/
theorem mergeH_eq_live_refreshed {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans)
    (q : Query) (hq : frame q = none → ∀ m, q ≠ secretAt x.1.1 m) :
    mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T q =
      liveHash sites roots cb (Salted.refreshed ok x r) fib T v y q := by
  have e : mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T =
      liveHash sites roots cb x fib T v y := rfl
  rw [e]
  cases hf : frame q with
  | none => exact (liveHash_off_actual sites roots cb ok x r fib T v y q (hq hf) hf).symm
  | some key =>
    unfold liveHash
    rw [rawReply _ fib T q hf, rawReply _ fib T q hf]

/-- UNTESTED. `OnPath` of the fixed physical environment against the live hash of the refreshed key, given the agreement along the reached queries. -/
theorem onPath_physical_refreshed {D : Finset Query} {S : Type} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans)
    (tp : Coins) (sign : S → Message → Option (Salt × Answer) → Option Sig × S) (d : Dig) (Inv : S → Prop)
    (law : ∀ s m, Inv s →
      (sign s m (opening d r T m)).1 = answerAt (mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T) x.1.1 m)
    (keep : ∀ s m, Inv s → Inv (sign s m (opening d r T m)).2)
    (p : Session) (i : ℕ) (s : S) (hs : Inv s)
    (hag : Local.Agree (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
      (mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T)
      (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s) :
    Local.OnPath (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign)
      (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s :=
  Local.onPath_of_agree _ _ _ _ _ _ _ p i s
    (onPath_physical (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp sign x.1.1 d r T Inv law keep p i s hs) hag

#print axioms mergeH_eq_live_refreshed
#print axioms onPath_physical_refreshed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
