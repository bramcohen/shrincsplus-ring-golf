import Uniform2754TransportBottomDriverOutput
namespace Uniform2754.Compiler
open ShrincsGolf Finset
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
abbrev Tape (n : ℕ) := Fin n → Answer
namespace Tape
variable {n : ℕ} (i : Fin n)
variable {K : Type} (w : Layout K) (a : K → Accepted)
def flag (p : Prop) : ℚ := if p then 1 else 0
end Tape
end
end Uniform2754.Compiler
