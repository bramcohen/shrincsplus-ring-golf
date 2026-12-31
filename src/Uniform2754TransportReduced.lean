import Uniform2754TransportStopped
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
structure Reduced (K S : Type) where
 next : S → Option K
 advance : S → Label → S
namespace Reduced
variable {K S : Type} [DecidableEq K] (c : Reduced K S)
variable [Fintype K]
end Reduced
end
end Uniform2754.Menu.Transport
