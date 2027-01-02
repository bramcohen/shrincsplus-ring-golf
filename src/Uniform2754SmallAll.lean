import Uniform2754SmallComplete
import Uniform2754SmallV1
import Uniform2754SmallV2
import Uniform2754SmallV3
import Uniform2754SmallV4
import Uniform2754SmallV5
import Uniform2754SmallV6
import Uniform2754SmallV7
import Uniform2754SmallV8
import Uniform2754SmallV9
import Uniform2754SmallV10
import Uniform2754SmallV11
import Uniform2754SmallV12
import Uniform2754SmallV13
import Uniform2754SmallV14
import Uniform2754SmallV15
import Uniform2754SmallV16
import Uniform2754SmallV17
import Uniform2754SmallV18
import Uniform2754SmallV19
import Uniform2754SmallV20
import Uniform2754SmallV21
import Uniform2754SmallV22
import Uniform2754SmallV23
import Uniform2754SmallV24
import Uniform2754SmallV25
import Uniform2754SmallV26
import Uniform2754SmallV27
import Uniform2754SmallV28

namespace Uniform2754.Small.Packed.Series
open Short2755.Primary.RootGame.Alias29
open Reentry ChainBins
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 60000

def bank : ℕ → Bank
  | 1 => Q1.v
  | 2 => Q2.v
  | 3 => Q3.v
  | 4 => Q4.v
  | 5 => Q5.v
  | 6 => Q6.v
  | 7 => Q7.v
  | 8 => Q8.v
  | 9 => Q9.v
  | 10 => Q10.v
  | 11 => Q11.v
  | 12 => Q12.v
  | 13 => Q13.v
  | 14 => Q14.v
  | 15 => Q15.v
  | 16 => Q16.v
  | 17 => Q17.v
  | 18 => Q18.v
  | 19 => Q19.v
  | 20 => Q20.v
  | 21 => Q21.v
  | 22 => Q22.v
  | 23 => Q23.v
  | 24 => Q24.v
  | 25 => Q25.v
  | 26 => Q26.v
  | 27 => Q27.v
  | 28 => Q28.v
  | _ => fun _ _ _ => 0

theorem allIssued (n : ℕ) (hn : 1 ≤ n) (cap : n ≤ 28) : Issued low n (bank n) := by
  interval_cases n
  · exact Q1.verified
  · exact Q2.verified
  · exact Q3.verified
  · exact Q4.verified
  · exact Q5.verified
  · exact Q6.verified
  · exact Q7.verified
  · exact Q8.verified
  · exact Q9.verified
  · exact Q10.verified
  · exact Q11.verified
  · exact Q12.verified
  · exact Q13.verified
  · exact Q14.verified
  · exact Q15.verified
  · exact Q16.verified
  · exact Q17.verified
  · exact Q18.verified
  · exact Q19.verified
  · exact Q20.verified
  · exact Q21.verified
  · exact Q22.verified
  · exact Q23.verified
  · exact Q24.verified
  · exact Q25.verified
  · exact Q26.verified
  · exact Q27.verified
  · exact Q28.verified

theorem allEnd (n : ℕ) (hn : 1 ≤ n) (cap : n ≤ 28) : endCheck n (bank n) = true := by
  interval_cases n <;> decide +kernel

theorem scalarAll {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} (hu : Width u)
    (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28)
    (h : LowMass H low (bank (Fintype.card H)) u) :
    Receipt (H:=H) u (fun b => scalarTable (111/100) (bound (bank (Fintype.card H)) u b)) :=
  complete (allIssued _ hn cap) hu (by omega) (allEnd _ hn cap) h

#print axioms scalarAll
#print axioms allIssued
#print axioms allEnd
end Uniform2754.Small.Packed.Series
