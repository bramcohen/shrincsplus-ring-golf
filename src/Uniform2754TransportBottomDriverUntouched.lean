import Uniform2754TransportBottomDriverAgrees
import Uniform2754TransportBottomDriverSwap
import Uniform2754TransportOwner
import Uniform2754TransportBottomDriverInstalled
namespace Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option exponentiation.threshold 550
set_option linter.constructorNameAsVariable false
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K)
 (b : Base) (T U : Table) (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A}
 {choose : A → K → Menu.Half × Menu.Half}
 (g : w.Complete b T d z n out choose) (again : List K) (fs : List (Visit w))
def AgreesOff (a : K → Accepted) {B : Type} (u : Setup K B) :=
 ∀ k, ¬vacant w a u k → U k = T k
end
end Uniform2754.Compiler.Tape
