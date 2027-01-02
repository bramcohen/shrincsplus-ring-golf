import Uniform2754ChainWarmProofTraceStreamDebt
import Uniform2754ChainWarmProofTraceStream64Q9S5
namespace WarmCore.Intake.Light.Stream.Stream64Q9
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def fine : List Nat := eval% b90List "6@H,8#sq8<mId//BG3q~%(ONL>MzP^sp{hHMP_T~($qQ__7O&n,PTc?70@~$f(<AIOI'Y6>?L'lg~;4(BmAJ)6tn<PRS~~~~~"
def wild : List Nat := eval% b90List "o@}1k8`U$AqXEk~eM$%4B9%c%|#l|~_j1Zrm'qKR7ib+~Bdf,<jyDlp?pJy~3lpfTb'[Xb#wp`~$y^Qq0Q/k08YLz~+YxnkQ.P[Bfa~:Uql8oZvao~Dd[n8r(G~8]v6|I"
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
