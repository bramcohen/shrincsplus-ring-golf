import Uniform2754LateProductAxis
import Uniform2754LateProductEndData

namespace Uniform2754.LateProduct

def peakAt (n u c j : Nat) (o : Bool) :=
  ((List.range (n+1)).map fun t => fastPeak n u c (proposed n u c 8) t o).getD j 0

theorem peakAt_eq {n u c j : Nat} (o : Bool) (hj : j ≤ n) :
    peakAt n u c j o = fastPeak n u c (proposed n u c 8) j o := by
  have h : j < n+1 := Nat.lt_succ_of_le hj
  simp [peakAt,List.getD,h]

def terminalCheck (C : Witness) (n u c : Nat) : Bool :=
  let good := Axis.check C Dot.pack fastH (peakAt n u c) n u c
  (List.range (n+1)).all fun k => good false k && good true k

end Uniform2754.LateProduct
