import Alias29ColumnOverlay
/- Independent tables and private coins, adapted from S2795.RedProjGen and RedProjGame.
Regenerate via alias29_column_projection.py. -/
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

set_option maxHeartbeats 85000
set_option maxRecDepth 1200
attribute [local irreducible] frame msg
variable (dec : BitVec 256 → Option Answer)
noncomputable def mergeH (g : Hash) (fib : FibTab) (T : DigTab) : Hash := @overlay Query (Salt × Message) (Option Answer) (BitVec 256) frame (fun q => g q) fib T

#print axioms mergeH
end Short2755.Primary.RootGame.Alias29.External.Projection
