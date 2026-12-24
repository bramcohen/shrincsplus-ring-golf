import Uniform2754LightScreenAssessed
import Uniform2754LightScreenFixedPk

/-! UNTESTED. The `kg` field of `LocalTest` is supplied by the fixed public key.

`ScreenFixedPk` gives one public key `pk0`, the value of the ideal key generation plan under the base table of the patched key, with the machine key generation returning `some pk0` under the live hash of
the refreshed key for every `r`, `T` (`keygen_fixed_pk`). `LocalRest` is `LocalTest` without `kg`: `mirror`, `paid` and `fix` for the opponent that holds `pk0`, the same opponent for every tape.
`Local.comparison_refreshed_pk` is `Local.comparison_refreshed` with `pk := pk0` and the `kg` premise gone; `rest` replaces `factor`. Retained, explicit and not proved: `law`, `perm`, `fixed`, `small`, credit at most
one, `rest` (`mirror`, `paid`, `fix` or retry one at each supported `(r,T)`), the retry bound, the two identifications and the amount. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
-- `Ans`, `siteBook` (`Alias29.Shortage`), `book`, `table`, `search` (`Alias29.Shortage.Final`) and
-- `publicTree` (`Alias29.Images.Tree`) are not visible from this namespace; without these opens they
-- were auto-bound implicits and the statements did not elaborate. `autoImplicit false` keeps it so.
open _root_.Alias29.Shortage (Ans siteBook)
open _root_.Alias29.Shortage.Final (book table search)
open _root_.Alias29.Images.Tree (publicTree)
set_option autoImplicit false
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000
open Stopped Windows RateAudit Experiment Alias29.Shortage.Replay

/-- UNTESTED. `LocalTest` without the key generation field. -/
structure Local.LocalRest {S : Type} (w : Env S) (sk : SecretKey) (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
    (g : Game Answer) (G : Starts → DigTab → Hash) (credit : Starts → DigTab → ℝ≥0∞) (aux : View → ℝ≥0∞)
    (r : Starts) (T : DigTab) : Prop where
  mirror : OnPath w (G r T) sk (config g) r T (a pk) 0 s
  paid : ∀ m, 1 ≤ usedAt (G r T) sk m
  fix : let b := lastView w (config g) r T a Q L s pk
        remainder w (G r T) sk (config g) r T pk g b → credit r T ≤ aux {b with otherBad := false}

/-- UNTESTED. The rest of a local test and the key generation give a local test. -/
theorem Local.LocalRest.test {S : Type} {w : Env S} {sk : SecretKey} {a : Player} {Q L : ℕ} {s : S} {pk : PublicKey}
    {g : Game Answer} {G : Starts → DigTab → Hash} {credit : Starts → DigTab → ℝ≥0∞} {aux : View → ℝ≥0∞}
    {r : Starts} {T : DigTab} (h : Local.LocalRest w sk a Q L s pk g G credit aux r T)
    (kg : evalWithAnswerFn (G r T) (machinePrograms candidate .keygen sk) = some pk) :
    LocalTest w sk a Q L s pk g G credit aux r T :=
  ⟨kg, h.mirror, h.paid, h.fix⟩

variable {S : Type} (w : Env S) (a : Player) (Q L : ℕ) (s : S)
variable (g : Game Answer) (dec : BitVec 256 → Option Answer) (row : Row)

def Local.comparison_refreshed_pk {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (loss : Pay D) (ok : Salted.Contains D) (x : Snapshot D) (v : Sites → Ans) (yy : Ans)
    (hx : x.2.2 = some (v,yy)) (fib : FibTab)
    (law : 𝒮[accDist (config g)] = 𝒮[decodeLaw dec]) (perm : permitted (Q-2) L)
    (aux : View → ℝ≥0∞) (small : ∀ c, aux c ≤ 1)
    (fixed : ∀ b e : List Answer, b.length = L → e.length = row.cap →
      Fixed g (opponent w a
        (evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v yy)) (Pk.kgPlan (publicTree x.1.1))) s).player
        (Q-2) L (observedCore aux) b e)
    (retry : Starts → DigTab → ℝ≥0∞)
    (rest : ∀ r ∈ support (saltSupply g), ∀ T ∈ support (ST dec),
      (rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v yy) ≤ 1) ∧
      (retry r T = 1 ∨ LocalRest w x.1.1 a Q L s
        (evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v yy)) (Pk.kgPlan (publicTree x.1.1))) g
        (fun r T => liveHash sites roots cb (Salted.refreshed ok x r) fib T v yy)
        (fun r T => rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v yy)) aux r T))
    (R' gap exc : ℝ≥0∞) (hret : takeEV g dec retry ≤ R' + gap + exc)
    (g' : Game Answer) (hg : g' = g)
    (adv' : ShrincsGolfCandidate.Bgs4.Ext2899.R97.Adv Salt Message Answer)
    (hadv : adv' = (opponent w a
      (evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v yy)) (Pk.kgPlan (publicTree x.1.1))) s).player)
    {amt : ℝ≥0∞}
    (hy : amt ≤ expectedValue (startTable Message)
        (fun r => stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (Salted.refreshed ok x r,(fib,w.coins)))
        - R' - gap - exc) :
    Comparison g' adv' (Q-2) L row amt :=
  Local.comparison_refreshed (w := w) (sk := x.1.1) (a := a) (Q := Q) (L := L) (s := s)
    (pk := evalWithAnswerFn (table ((search (factory sites roots cb)).patched x.1 v yy)) (Pk.kgPlan (publicTree x.1.1)))
    (g := g) (dec := dec) (row := row) sites roots cb loss ok x v yy hx fib rfl law perm aux small fixed retry
    (fun r hr T ht => ⟨(rest r hr T ht).1, (rest r hr T ht).2.imp_right
      (fun h => h.test (keygen_fixed_pk sites roots cb ok x r fib T v yy x.1.1))⟩)
    R' gap exc hret g' hg adv' hadv hy

#print axioms Local.comparison_refreshed_pk
end
end Short2755.Primary.RootGame.Alias29.External.Projection
