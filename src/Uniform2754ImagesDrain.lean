import Uniform2754ImagesFeedStep
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type}
structure Cursor (V : Type) where
 fuel : ℕ
 position : ℕ
 buffer : Buffer V
 pending : List (V × V)
variable (r : V → V → Bool) (get : ℕ → Option V)
end Uniform2754.Calls.Stream
