import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream32Q9S5
namespace WarmCore.Intake.Light.Stream.Stream32Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "k%CY)?#zN59f{iMJfb@~*sWrA,9=tfRY2@pmL`c~75rr82|k{:J%216q]U~)[IbI+SQ;n(:kn]Qn~$#GBJ46d)F)2e4ke~*;<xz@Ai8pUNNd~~~~"
def wild : List Nat := eval% b90List "%Ri'.]75a'_n.N~&5/{N'],|ouZ$j~$5j.ndeRtn6a;8~$KrqdY3F'gY;R0~_HJaqe`Q`h0_%~6_3>>`GNQv3Yf~D{1'V|^awF#c~{H.qlmm*j4~$GgDMI]M,~qcl}Bq"
theorem allStages : (List.range 6).all s.test = true := by
  exact List.all_eq_true.mpr (fun i hi => h6.passed i (List.mem_range.mp hi))
theorem paid : (List.range 10).map (gross (eligible (s.state 6)) 9) = fine := by
  rw [← h6.seen]
  decide +kernel
theorem lost : (List.range 10).map (s.old 6) = wild := by
  rw [← h6.costs]
  decide +kernel
#print axioms allStages
#print axioms paid
#print axioms lost
