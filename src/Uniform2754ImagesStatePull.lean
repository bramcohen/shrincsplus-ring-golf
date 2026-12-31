import Uniform2754ImagesDrain
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V S : Type}
structure Provides (next : S → Option (V × S)) (get : ℕ → Option V) where
 atIndex : S → ℕ → Prop
 step : ∀ s i v, atIndex s i → get i = some v →
  ∃ t, next s = some (v,t) ∧ atIndex t (i+1)
variable (r : V → V → Bool) (next : S → Option (V × S))
end Uniform2754.Calls.Stream
