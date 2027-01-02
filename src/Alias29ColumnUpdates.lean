import Alias29ColumnMixed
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
theorem mergeH_update_N (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (hq : frame q = none) (u : BitVec 256) :
    Function.update (mergeH g fib T) q u = mergeH (Function.update g q u) fib T :=
  update_o frame (fun q => g q) fib T q hq u
theorem mergeH_update_H (g : Hash) (fib : FibTab) (T : DigTab)
    (r : Salt) (m : Message) (o : Option Answer) (v : BitVec 256) :
    Function.update (mergeH g fib T) (msg r m) v =
      mergeH g (Function.update fib ((r,m),o) v) (Function.update T (r,m) o) :=
  update_i frame (fun q => g q) fib T (msg r m) (r,m) (fun _ => frame_eq) o v

#print axioms mergeH_update_H
end Short2755.Primary.RootGame.Alias29.External.Projection
