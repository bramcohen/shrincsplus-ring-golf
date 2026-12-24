import Uniform2754LightScreenRetryEV
import Uniform2754LightScreenTakeEV

/-! UNTESTED. A `Comparison` from the refreshed stake of a fixed entry.

`Local.comparison_of_identified` at the live-hash map `G r T = liveHash (refreshed x r) fib T v y` and the credit `rebate (loss (renewed (refreshed x r) fib T).1 v y)`, for an amount below the
refreshed stake average minus an admissible retry, a gap and an exceptional term (`amount_of_charges`, `refreshed_stake_eq_takeEV`). The premises that remain, all explicit and none proved here:
`law`, `perm`, `fixed` (for the opponent of `assess`), `small`, `factor` (credit at most one, and at each supported `(r,T)` either retry one or a `LocalTest` for these `G` and `credit`), the retry
bound `hret`, the identifications `hg` and `hadv`, and the amount `hy`. Nothing about `Charged` is claimed. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
-- `Ans`, `siteBook` (`Alias29.Shortage`) and `book` (`Alias29.Shortage.Final`) are not visible from
-- this namespace; without these opens they were auto-bound implicits, so `hx` and `loss … v` did
-- not typecheck and `liveHash sites …` hit the recursion limit. `autoImplicit false` keeps it so.
open _root_.Alias29.Shortage (Ans siteBook)
open _root_.Alias29.Shortage.Final (book)
set_option autoImplicit false
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000
open Stopped Windows RateAudit Experiment Alias29.Shortage.Replay

variable {S : Type} (w : Env S) (sk : SecretKey) (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
variable (g : Game Answer) (dec : BitVec 256 → Option Answer) (row : Row)

def Local.comparison_refreshed {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
    (loss : Pay D) (ok : Salted.Contains D) (x : Snapshot D) (v : Sites → Ans) (yy : Ans)
    (hx : x.2.2 = some (v,yy)) (fib : FibTab) (hsk : x.1.1 = sk)
    (law : 𝒮[accDist (config g)] = 𝒮[decodeLaw dec]) (perm : permitted (Q-2) L)
    (aux : View → ℝ≥0∞) (small : ∀ c, aux c ≤ 1)
    (fixed : ∀ b e : List Answer, b.length = L → e.length = row.cap →
      Fixed g (opponent w a pk s).player (Q-2) L (observedCore aux) b e)
    (retry : Starts → DigTab → ℝ≥0∞)
    (factor : ∀ r ∈ support (saltSupply g), ∀ T ∈ support (ST dec),
      (rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v yy) ≤ 1) ∧
      (retry r T = 1 ∨ LocalTest w sk a Q L s pk g
        (fun r T => liveHash sites roots cb (Salted.refreshed ok x r) fib T v yy)
        (fun r T => rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v yy)) aux r T))
    (R' gap exc : ℝ≥0∞) (hret : takeEV g dec retry ≤ R' + gap + exc)
    (g' : Game Answer) (hg : g' = g)
    (adv' : ShrincsGolfCandidate.Bgs4.Ext2899.R97.Adv Salt Message Answer) (hadv : adv' = (opponent w a pk s).player)
    {amt : ℝ≥0∞}
    (hy : amt ≤ expectedValue (startTable Message)
        (fun r => stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (Salted.refreshed ok x r,(fib,w.coins)))
        - R' - gap - exc) :
    Comparison g' adv' (Q-2) L row amt := by
  subst hsk
  rw [refreshed_stake_eq_takeEV sites roots cb a Q loss w g dec ok x v yy hx fib] at hy
  exact Local.comparison_of_identified w x.1.1 a Q L s pk g dec row law perm
    (fun r T => liveHash sites roots cb (Salted.refreshed ok x r) fib T v yy)
    (fun r T => rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v yy)) aux small fixed retry factor
    g' hg adv' hadv (amount_of_charges _ _ R' gap exc amt hret hy)

#print axioms Local.comparison_refreshed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
