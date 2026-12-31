import Alias29ColumnMessage
import Alias29ColumnRandom
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable (dec : BitVec 256 → Option Answer)
noncomputable def decodeLaw := dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))
abbrev DigTab : Type := Salt × Message → Option Answer
abbrev FibTab : Type := (Salt × Message) × Option Answer → BitVec 256
noncomputable def ST : ProbComp DigTab := tab fun _ => decodeLaw dec
noncomputable def SF : ProbComp FibTab := tab fun k => unifFiber dec k.2
#print axioms ST
#print axioms SF
end Short2755.Primary.RootGame.Alias29.External.Projection
