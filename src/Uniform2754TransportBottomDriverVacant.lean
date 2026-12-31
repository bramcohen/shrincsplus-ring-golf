import Uniform2754TransportBottomDriverSchedule
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
def selectedRegion (q : Query) :=
 ∃ o, middle o ∧ w.addresses (addr q) o
def gate : Gate sz (K × Coord) := fun _ q _ => decide (selectedRegion w q)
def vacant (k : Cell) : Prop :=
 LocalKey k ∧ ∀ r, w.legitimate a r → (w.build a u).cell (original (w.build a u)) r ≠ k
end
end Uniform2754.Compiler.Tape
