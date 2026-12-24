import Uniform2754LightScreenEntry
import Uniform2754LightScreenStartLaw
import Uniform2754LightScreenDecConst

/-! UNTESTED. The refreshed stake of a fixed snapshot is a `takeEV` of `Local.wonAt`.

Fix a pool key `x` whose entry is `some (v,y)`, a fibre table `fib`, a coin tape `tp` and a key-independent decoder `dec`. The average over the new starts of the stake at the refreshed key
(`startTable Message`, equal to the salt supply of `assess` by `startTable_eq_saltSupply`) is `takeEV g dec (Local.wonAt w sk a Q G credit)` for any environment `w` with `w.coins = tp`,
`sk = x.1.1`, and, varying with the draw `(r,T)`:
`G r T = liveHash sites roots cb (refreshed ok x r) fib T v y` and
`credit r T = rebate (loss (renewed (refreshed ok x r) fib T).1 v y)`.
Nothing about `Charged`, `LocalTest` or `Fixed` is claimed. Remaining factors of `assess` for these `G` and `credit`: the premises `kg`, `mirror`, `paid`, `fix` of `LocalTest` at each `(r,T)`
(`G r T` is the live hash, not the physical `mergeH G0 fib T`; the identification of the two needs the salt reading of `ScreenSaltRead` and the keygen invariance under the fill), the
identifications of game and adversary, and the amount bound. -/
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (a : Player) (Q : Nat) (loss : Pay D)

theorem refreshed_key (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) :
    (Salted.refreshed ok x r).1.1 = x.1.1 := rfl

theorem refreshed_entry (ok : Salted.Contains D) (x : Snapshot D) (r : Starts) :
    (Salted.refreshed ok x r).2.2 = x.2.2 := rfl

/-- UNTESTED. One term of the average, for a free snapshot `x'`. -/
theorem expense_eq_wonAt {S : Type} (w : Env S) (sk : SecretKey) (v : Sites → Ans) (y : Ans)
    (fib : FibTab) (x' : Snapshot D) (hx' : x'.2.2 = some (v,y)) (hk : x'.1.1 = sk) (T : DigTab) :
    expense sites roots cb a Q x' fib T loss w.coins =
      ind (succeeds a sk Q (liveHash sites roots cb x' fib T v y) w.coins) *
        rebate (loss (renewed x' fib T).1 v y) := by
  -- Not `:= hk`: the kernel then checks `(renewed x' fib T).1.1 ≡ x'.1.1` for an opaque `x'` by
  -- eta on the pair, which tries `weave x'.1.2 (mergeH ...) ≡ x'.1.2` and unfolds the whole
  -- fibre table (excessive memory). Splitting `x'` first leaves only `renewedKey`'s concrete case.
  have hs : (renewed x' fib T).1.1 = sk := by
    obtain ⟨⟨sk',u⟩,c,o⟩ := x'
    exact (renewedKey fib T sk' u c o).trans hk
  unfold expense expenseAt optionPay
  simp only [hx', weight, hs]

/-- UNTESTED. General form: the snapshot is a free function `X` of the start. -/
theorem stake_eq_takeEV_gen {S : Type} (w : Env S) (g : Game Answer)
    (dec : BitVec 256 → Option Answer) (X : Starts → Snapshot D) (sk : SecretKey)
    (v : Sites → Ans) (y : Ans) (hX : ∀ r, (X r).2.2 = some (v,y)) (hK : ∀ r, (X r).1.1 = sk)
    (fib : FibTab) :
    expectedValue (saltSupply g)
        (fun r => stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (X r,(fib,w.coins))) =
      takeEV g dec (Local.wonAt w sk a Q
        (fun r T => liveHash sites roots cb (X r) fib T v y)
        (fun r T => rebate (loss (renewed (X r) fib T).1 v y))) := by
  have h1 : ∀ r, stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (X r,(fib,w.coins)) =
      expectedValue (ST dec) (fun T => expense sites roots cb a Q (X r) fib T loss w.coins) :=
    fun r => rfl
  have h2 : ∀ r T, expense sites roots cb a Q (X r) fib T loss w.coins =
      Local.wonAt w sk a Q (fun r T => liveHash sites roots cb (X r) fib T v y)
        (fun r T => rebate (loss (renewed (X r) fib T).1 v y)) r T :=
    fun r T => expense_eq_wonAt sites roots cb a Q loss w sk v y fib (X r) (hX r) (hK r) T
  have h3 : ∀ r, stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (X r,(fib,w.coins)) =
      expectedValue (ST dec) (Local.wonAt w sk a Q
        (fun r T => liveHash sites roots cb (X r) fib T v y)
        (fun r T => rebate (loss (renewed (X r) fib T).1 v y)) r) := by
    intro r
    rw [h1 r]
    exact congrArg (expectedValue (ST dec)) (funext (h2 r))
  have h4 := congrArg (expectedValue (saltSupply g)) (funext h3)
  exact h4

/-- UNTESTED. The refreshed stake averaged over the new starts, as a `takeEV` of `wonAt`. -/
theorem refreshed_stake_eq_takeEV {S : Type} (w : Env S) (g : Game Answer) (dec : BitVec 256 → Option Answer)
    (ok : Salted.Contains D) (x : Snapshot D) (v : Sites → Ans) (y : Ans) (hx : x.2.2 = some (v,y))
    (fib : FibTab) :
    expectedValue (startTable Message)
        (fun r => stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (Salted.refreshed ok x r,(fib,w.coins))) =
      takeEV g dec (Local.wonAt w x.1.1 a Q
        (fun r T => liveHash sites roots cb (Salted.refreshed ok x r) fib T v y)
        (fun r T => rebate (loss (renewed (Salted.refreshed ok x r) fib T).1 v y))) := by
  have e : startTable Message = saltSupply g := startTable_eq_saltSupply g
  have main := stake_eq_takeEV_gen sites roots cb a Q loss w g dec (Salted.refreshed ok x) x.1.1 v y
    (fun r => (refreshed_entry ok x r).trans hx) (fun r => refreshed_key ok x r) fib
  exact Eq.trans (congrArg (fun t => expectedValue t
    (fun r => stake sites roots cb (fun _ : Snapshot D => dec) a Q loss (Salted.refreshed ok x r,(fib,w.coins)))) e) main

#print axioms expense_eq_wonAt
#print axioms stake_eq_takeEV_gen
#print axioms refreshed_stake_eq_takeEV
end
end Alias29.Shortage.Replay
