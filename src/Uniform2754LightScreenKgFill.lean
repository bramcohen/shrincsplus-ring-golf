import Uniform2754LightScreenPlain
import Uniform2754LightScreenOutside

/-! UNTESTED. The key generation value is the same for the original and the refreshed key.

A plain query (unframed and not salt-tagged) is no secret address, since `secretTag` gives `qLow (secretAt sk m) = 2`. So `liveHash_off` applies at every plain query, and `pathIn_eval` with the
ideal plan of `kgPlan_publicTree_plain` gives the same value of the machine key generation under `liveHash x` and under `liveHash (refreshed ok x r)`, for every `r`, `T`, `fib`, `v`, `y`; hence one fixed
public key for all supported `r`, `T` as soon as it is one for the original key (`kg_liveHash_refreshed`). Premises, named and not proved: `hpl` and `hpr`, pick stability of the left and root placement under
the fill (as in `liveHash_off`). The zero and failure cases are not involved. -/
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
set_option maxHeartbeats 400000
set_option maxRecDepth 3600

variable {D : Finset Query}

/-- UNTESTED. A plain query is no secret address. -/
theorem plain_ne_secret {q : Query} (hq : Plain q) (sk : SecretKey) (m : Message) : q ≠ secretAt sk m := by
  intro e
  have h2 : qLow q = 2 := e ▸ secretTag sk m
  have h3 := hq.2
  unfold Salted.saltFrame at h3
  rw [if_pos h2] at h3
  exact Option.some_ne_none _ h3

/-- UNTESTED. The machine key generation has the same value under the live hash of the original and of the refreshed key. -/
theorem keygen_liveHash_refreshed (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey)
    (hpl : ((search (factory sites roots cb)).order.left x.1.1).pick (Salted.fill ok x.1.1 x.1.2 r) =
      ((search (factory sites roots cb)).order.left x.1.1).pick x.1.2)
    (hpr : ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install (Salted.fill ok x.1.1 x.1.2 r) v) =
      ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install x.1.2 v)) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) =
      evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) := by
  rw [eval_machinePrograms_keygen, eval_machinePrograms_keygen,
    (Tree.keygenPhysical sk (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y)).1,
    (Tree.keygenPhysical sk (liveHash sites roots cb x fib T v y)).1,
    pathIn_eval (liveHash sites roots cb x fib T v y) (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y)
      Plain (fun q hq => liveHash_off sites roots cb ok x r fib T v y q
        (fun m => plain_ne_secret hq x.1.1 m) hpl hpr hq.1) _ (kgPlan_publicTree_plain _ sk)]

/-- UNTESTED. One public key for the original and the refreshed key. -/
theorem kg_liveHash_refreshed (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback) (ok : Salted.Contains D)
    (x : Snapshot D) (r : Starts) (fib : FibTab) (T : DigTab) (v : Sites → Ans) (y : Ans) (sk : SecretKey)
    (pk : PublicKey)
    (hpl : ((search (factory sites roots cb)).order.left x.1.1).pick (Salted.fill ok x.1.1 x.1.2 r) =
      ((search (factory sites roots cb)).order.left x.1.1).pick x.1.2)
    (hpr : ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install (Salted.fill ok x.1.1 x.1.2 r) v) =
      ((search (factory sites roots cb)).order.root x.1.1).pick
        (((search (factory sites roots cb)).order.left x.1.1).install x.1.2 v))
    (kg : evalWithAnswerFn (liveHash sites roots cb x fib T v y) (machinePrograms candidate .keygen sk) = some pk) :
    evalWithAnswerFn (liveHash sites roots cb (Salted.refreshed ok x r) fib T v y) (machinePrograms candidate .keygen sk) = some pk :=
  (keygen_liveHash_refreshed sites roots cb ok x r fib T v y sk hpl hpr).trans kg

#print axioms plain_ne_secret
#print axioms keygen_liveHash_refreshed
#print axioms kg_liveHash_refreshed
end
end Alias29.Shortage.Replay
