import Uniform2754TransportPrefix
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
structure Machine (K S : Type) where
 next : S → Option K
 advance : S → Answer → S
namespace Machine
variable {K S : Type} (c : Machine K S)
variable [Fintype K]
end Machine
end
end Uniform2754.Menu.Transport
