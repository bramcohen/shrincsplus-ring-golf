import Alias29ColumnLocalAction
import Alias29ColumnReply
import Uniform2754LightScreenPhysical

/-! UNTESTED. The signer of the physical environment as a function of the opening only, the same for every state and every tape.

A stateless signer `sig m o` (the state is passed through) makes the premise of `onPath_physical` a statement about the opening alone: `Inv` is always true and `keep` is trivial.
The premise splits by the two shapes of the opening of a message, a chosen salt with its answer, or no accepted salt, so the failure case is stated and not inferred from
successful signatures. The signer `sig` is fixed before the draws `d`, `r`, `T`; the premise is stated per draw, so a supported-tape hypothesis on `T` enters only as the caller's
hypothesis on the draw. Whether the machine signer `answerAt (mergeH G fib T) sk` has this form for the actual plan is not shown here. -/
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

/-- UNTESTED. A signer that ignores the state, with the opening as its only input, is on the path when it agrees with the machine on both shapes of the opening. -/
theorem onPath_stateless {S : Type} (G : Hash) (fib : FibTab) (tp : Coins)
    (sig : Message → Option (Salt × Answer) → Option Sig)
    (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
    (win : ∀ m x y, opening d r T m = some (x,y) →
      sig m (some (x,y)) = answerAt (mergeH G fib T) sk m)
    (lose : ∀ m, opening d r T m = none → sig m none = answerAt (mergeH G fib T) sk m)
    (p : Session) (i : ℕ) (s : S) :
    Local.OnPath (physicalEnv G fib tp (fun z m o => (sig m o,z))) (mergeH G fib T) sk d r T p i s := by
  refine onPath_physical_all G fib tp (fun z m o => (sig m o,z)) sk d r T ?_ p i s
  intro z m
  show sig m (opening d r T m) = _
  rcases ho : opening d r T m with _ | ⟨x,y⟩
  · exact lose m ho
  · exact win m x y ho

#print axioms onPath_stateless
end
end Short2755.Primary.RootGame.Alias29.External.Projection
