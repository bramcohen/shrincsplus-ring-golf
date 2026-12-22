import Uniform2754IncompleteSideIndex
namespace Uniform2754.SideEval
set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem decodeTable : (List.range 2048).all (fun b =>
    decide (0 < b → endpoint (decode b).1 (decode b).2 = b)) = true := by
  decide +kernel

theorem decodeBack {b : Nat} (pos : 0 < b) (small : b < 2048) :
    endpoint (decode b).1 (decode b).2 = b :=
  (of_decide_eq_true (List.all_eq_true.mp decodeTable b (List.mem_range.mpr small))) pos

theorem feeZero (m L h c p stop v : Nat) (pos : 0 < m) :
    fee m L h c p stop 1024 v = 0 := by
  have e : 10-(radius 1024).log2 = 0 := by decide
  simp only [fee,e,if_neg (Nat.not_le.mpr pos)]

#print axioms decodeBack
#print axioms feeZero
end Uniform2754.SideEval
