import Uniform2754ImagesKeptEvaluate
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

variable {S : Type} (z : Code S) (sk : SecretKey) (m : Message) (h : Hash)
def follow (n k : ℕ) (s : S) (t : Salt) : Decision S → ℕ
 | .skip => calls h (run z sk m n (k+1) s (t+1))
 | .retry v => calls h (run z sk m n k v (t+1))
 | .issue _ => 0
theorem run_cost (n k : ℕ) (s : S) (t : Salt) :
  calls h (run z sk m (n+1) (k+1) s t) =
    1 + (calls h (z.visit sk m s k t (h (msg t m))) +
      follow z sk m h n k s t (evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))))) := by
  rw [run,calls_bind,calls_hQuery,evalHash,calls_bind]
  cases evalWithAnswerFn h (z.visit sk m s k t (h (msg t m))) <;> rfl
#print axioms run_cost

end
end Alias29.U2754.Images.Kept

