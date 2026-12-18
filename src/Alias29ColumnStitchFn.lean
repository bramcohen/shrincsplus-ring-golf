import Alias29ColumnStitch
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 24000
set_option maxRecDepth 450
set_option exponentiation.threshold 10000
attribute [local irreducible] frame msg tab

def splice (g h : Hash) : Hash := @stitch Query (Counter92.Salt × Message) (BitVec 256)
  frame (fun q => g q) (fun q => h q)
#print axioms splice
end
end Short2755.Primary.RootGame.Alias29.External.Projection
