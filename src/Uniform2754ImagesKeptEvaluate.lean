import Uniform2754ImagesKeptProgram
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

attribute [local irreducible] pack unpack
variable {S : Type} (z : Code S) (sk : SecretKey) (m : Message) (h : Hash)

theorem evalHash (k : Query) : evalWithAnswerFn h (hQuery k) = h k := rfl
theorem low : 1 ≤ calls h (programs z .sign (sk,m)) := by
  change 1 ≤ calls h (sign z sk m)
  rw [sign,calls_bind,calls_hQuery]
  exact Nat.le_add_right _ _
theorem activate (s : S) (hs : evalWithAnswerFn h (z.prepare sk) = some s) :
    evalWithAnswerFn h (programs z .sign (sk,m)) =
      evalWithAnswerFn h (run z sk m (2^26) 26 s (start (h (secretAt sk m)))) := by
  change evalWithAnswerFn h (sign z sk m) = _
  simp only [sign,evalWithAnswerFn_bind,evalHash,hs]
theorem work (s : S) (hs : evalWithAnswerFn h (z.prepare sk) = some s) :
    calls h (programs z .sign (sk,m)) =
      1 + (calls h (z.prepare sk) + calls h (run z sk m (2^26) 26 s (start (h (secretAt sk m))))) := by
  change calls h (sign z sk m) = _
  simp only [sign,calls_bind,calls_hQuery,evalHash,hs]

end
end Alias29.U2754.Images.Kept

