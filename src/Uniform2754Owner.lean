import Alias29PortGeo
import Alias29PortCostSound
namespace Uniform2754.Owner
open Finset Alias29.SearchCost ShrincsGolfCandidate.Match
noncomputable section
open ShrincsGolfCandidate.Match (pr)
def ftsWeight (k : ℕ) := if k < 2 then 8 else 1
def mHalfCap : ℕ → ℕ | 4 => 25 | 5 => 17 | _ => 15
def ownerCap : ℕ → ℕ | 4 => 616 | 5 => 274 | _ => 211
def ownerShape (u : ℕ) : Shp :=
 let h := Shp.join 0 (mHalfCap u) (.tip 5) (.tip 5)
 .join 0 (ownerCap u) h h
end
end Uniform2754.Owner
