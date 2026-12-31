import Alias29Concrete
import Uniform2754DrawLayout

namespace Uniform2754.Calls.Hypertree
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node Ans tr)
open Alias29.SearchCost (Space)
noncomputable section
abbrev TopTable := Orc Node Ans (tr (Alias29.SearchCost.index 3))
abbrev Tape (i : ℕ) := Space (tr i)
end
end Uniform2754.Calls.Hypertree

namespace Uniform2754.Calls.Fixed
open Alias29 (S1 S2 S3)
open Alias29.U2754.Digest (X)
noncomputable section
abbrev Forest := (S1 X → Hypertree.Tape 0) × (S2 X → Hypertree.Tape 1) × (S3 → Hypertree.Tape 2)
end
end Uniform2754.Calls.Fixed
