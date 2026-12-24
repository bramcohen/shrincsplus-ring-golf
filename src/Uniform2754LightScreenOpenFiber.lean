import Uniform2754LightScreenFiber
import Uniform2754LightScreenRefreshSign

/-! UNTESTED. `ScreenFiber` for the refreshed family: the hash of draw `(r,T)` is `liveHash (refreshed ok x r) fib T v y`, which depends on `r` through the table, not only through `T`.

`fiberSigR` is `fiberSig` with the base hash `G` replaced by a family `Gf r` of tables. For a set `Sup` of supported draws, the one stateless signer `fiberSigR` returns, at the opening `opening d r T m`, the answer of any supported draw
with that opening (`fiberSigR_spec`), provided

  `uni : forall supported (r,T), (r',T'), forall m, opening d r T m = opening d r' T' m -> answerAt (liveHash (refreshed ok x r) fib T ..) sk m = answerAt (liveHash (refreshed ok x r') fib T' ..) sk m`.

This `uni` is the exact uniformity needed: the refreshed answer is a function of the opening alone on supported draws. It is stated, not proved, and nothing asserts the machine meets it. No equality with the unrefreshed
answer is used. `onPath_physical_fiber` feeds the signer to `onPath_physical_direct`, with the state ignored (`Inv` always true), reached avoidance as the only other premise. -/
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
open Alias29.Shortage.Replay

/-- UNTESTED. The answer of any supported draw with this opening, hash taken from a family indexed by the start. -/
def fiberSigR (Gf : Starts → Hash) (fib : FibTab) (sk : SecretKey) (d : Dig)
    (Sup : Starts → DigTab → Prop) : Message → Option (Salt × Answer) → Option Sig :=
  fun m o => if h : ∃ p : Starts × DigTab, Sup p.1 p.2 ∧ opening d p.1 p.2 m = o then
    answerAt (mergeH (Gf h.choose.1) fib h.choose.2) sk m else none

/-- UNTESTED. On supported draws the chosen signer gives the answer of that draw. -/
theorem fiberSigR_spec (Gf : Starts → Hash) (fib : FibTab) (sk : SecretKey) (d : Dig)
    (Sup : Starts → DigTab → Prop)
    (uni : ∀ r T r' T', Sup r T → Sup r' T' → ∀ m, opening d r T m = opening d r' T' m →
      answerAt (mergeH (Gf r) fib T) sk m = answerAt (mergeH (Gf r') fib T') sk m)
    (r : Starts) (T : DigTab) (hs : Sup r T) (m : Message) :
    fiberSigR Gf fib sk d Sup m (opening d r T m) = answerAt (mergeH (Gf r) fib T) sk m := by
  unfold fiberSigR
  have h : ∃ p : Starts × DigTab, Sup p.1 p.2 ∧ opening d p.1 p.2 m = opening d r T m :=
    ⟨(r,T),hs,rfl⟩
  obtain ⟨hs',he⟩ := h.choose_spec
  -- not `rw [dif_pos h]`: the branches have type `Option Sig` in the statement but
  -- `Option (Output candidate.sizes .sign)` in `answerAt`, so the `dite` pattern is not found.
  exact (dif_pos h).trans (uni _ _ r T hs' hs m he)

/-- UNTESTED. `OnPath` against the refreshed live hash at every supported draw, with one stateless signer. -/
theorem onPath_physical_fiber {D : Finset Query} {S : Type} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (ok : Salted.Contains D) (x : Snapshot D) (fib : FibTab) (v : Sites → Ans) (y : Ans)
    (tp : Coins) (d : Dig) (Sup : Starts → DigTab → Prop)
    (uni : ∀ r T r' T', Sup r T → Sup r' T' → ∀ m, opening d r T m = opening d r' T' m →
      answerAt (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 m =
        answerAt (liveHash sites roots cb (Salted.refreshed ok x r') fib T' v y) x.1.1 m)
    (r : Starts) (T : DigTab) (hs : Sup r T) (p : Session) (i : ℕ) (s : S)
    (hav : Local.Avoid (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp
        (fun z m o => (fiberSigR (fun r => table ((search (factory sites roots cb)).patched
          (Salted.refreshed ok x r).1 v y)) fib x.1.1 d Sup m o, z)))
      (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T (fun _ => True) p i s) :
    Local.OnPath (physicalEnv (table ((search (factory sites roots cb)).patched x.1 v y)) fib tp
        (fun z m o => (fiberSigR (fun r => table ((search (factory sites roots cb)).patched
          (Salted.refreshed ok x r).1 v y)) fib x.1.1 d Sup m o, z)))
      (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 d r T p i s :=
  by
  -- The live hash is the merged table of the patched refreshed key, stated once by `rfl` (which
  -- unfolds `liveHash` only), and the signer's answer is reduced by `dsimp` before `fiberSigR_spec`
  -- is applied. Leaving both to unification in `law` hit the recursion limit.
  have hl : ∀ r T, liveHash sites roots cb (Salted.refreshed ok x r) fib T v y =
      mergeH ((fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) r) fib T := fun _ _ => rfl
  have uni' : ∀ r T r' T', Sup r T → Sup r' T' → ∀ m, opening d r T m = opening d r' T' m →
      answerAt (mergeH ((fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) r) fib T) x.1.1 m = answerAt (mergeH ((fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) r') fib T') x.1.1 m := by
    intro r T r' T' h1 h2 m ho
    rw [← hl, ← hl]
    exact uni r T r' T' h1 h2 m ho
  have law : ∀ (s : S) m, True →
      ((fun z m o => (fiberSigR (fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) fib x.1.1 d Sup m o, z)) s m (opening d r T m)).1 = answerAt (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) x.1.1 m := by
    intro s m _
    rw [hl]
    dsimp only
    exact fiberSigR_spec (fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) fib x.1.1 d Sup uni' r T hs m
  exact onPath_physical_direct sites roots cb ok x r fib T v y tp (fun z m o => (fiberSigR (fun r => table ((search (factory sites roots cb)).patched (Salted.refreshed ok x r).1 v y)) fib x.1.1 d Sup m o, z)) d (fun _ => True)
    law (fun _ _ _ => trivial) p i s trivial hav

#print axioms fiberSigR_spec
#print axioms onPath_physical_fiber
end
end Short2755.Primary.RootGame.Alias29.External.Projection
