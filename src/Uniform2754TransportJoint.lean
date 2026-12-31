import Uniform2754TransportSite
namespace Uniform2754.Menu.Transport
open Finset Fintype
open scoped Classical
noncomputable section
variable {D Ω : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
def allowed (i : D) : Finset Label := univ \ E i
def box := piFinset (allowed E)
variable [Fintype Ω]
end
end Uniform2754.Menu.Transport
