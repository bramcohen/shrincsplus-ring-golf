import Alias29ColumnStitchFn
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

theorem splice_left (g h : Hash) {q : Query} (e : frame q = none) (v : BitVec 256) :
    Function.update (splice g h) q v = splice (Function.update g q v) h :=
  @stitch_left Query (Counter92.Salt × Message) (BitVec 256) _ frame (fun q => g q) (fun q => h q) q e v
theorem splice_right (g h : Hash) {q : Query} (e : frame q ≠ none) (v : BitVec 256) :
    Function.update (splice g h) q v = splice g (Function.update h q v) :=
  @stitch_right Query (Counter92.Salt × Message) (BitVec 256) _ frame (fun q => g q) (fun q => h q) q e v

#print axioms splice_right
end
end Short2755.Primary.RootGame.Alias29.External.Projection
