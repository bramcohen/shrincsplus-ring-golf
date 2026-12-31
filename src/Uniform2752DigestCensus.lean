import Uniform2752DigestLayout
import Alias29PortProb
namespace Uniform2752.Digest
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (X Route Ranks)
open Finset ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
abbrev Mark := Packet → Token
def pick (mark : Mark) (a : BitVec 256) : Option Place :=
 if h : good a then
  let u := layout ⟨a,h⟩
  if u.2 = mark u.1 then some u.1.1 else none
 else none
variable (mark : Mark)
end
end Uniform2752.Digest
