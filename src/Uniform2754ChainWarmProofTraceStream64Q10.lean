import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q10S5
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List ":MtR#nvB>Nh6VIR5%,%~%e_{*t7^VFU;^CD_>lF~)stY']W='+FzxgB4Ab~%bolghSC/rRI_q>w[~Msa@y*Xw'80@#VF~%kX_#wPN?`uv(q~~~~~"
def wild : List Nat := eval% b90List "gLx<D##1c?3)Y+~g.HG`JO*r{NmA.~PhdlsgY-A_?l#K~Bq}U@<{blc{7m-~.OuR6hgi.;,fO@~$R{tZR,YAA?JgI~;:hR;|3u:A1,~z;Q+2KK<[^~%1qQ'RfQ6~/h/&B<t~,@8'F1"
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 11).map (gross (eligible (s.state 6)) 10) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 11).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
