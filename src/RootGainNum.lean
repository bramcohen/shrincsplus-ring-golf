import RootDistinctTape
import RootEarlyPrice
namespace Short2755.Primary.RootGame.Gain
open Windows Coverage Credit Shared RateAudit
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def tune (w : Row) := {w with theta := if w.cap = 1024 then w.theta * (709/1000) else w.theta}
def aim : ℚ := 99309249/10^8
def ordinary : ℚ := 999774/10^6
def priceCap (w : Row) : ℚ := match w.cap with
  | 1024 => 10449/10^6
  | 611382492 => 12966/10^6
  | 2056437386 => 13978/10^6
  | 5333738689 => 16399/10^6
  | _ => Flex.budget w
def hazard (w : Row) (p : ℚ) :=
  Alt131.c+(cost (target .equal w) .equal - Flex.budget w + p)/2^127-floorQ
def arg (w : Row) (p : ℚ) := (w.lo:ℚ)*hazard w p*(1+2*hazard w p)
def rate (w : Row) (p : ℚ) := floorQ+(1-l6 (arg w p))/w.lo
def bill (w : Row) (v : ℚ) := biasFactor *
  (tier*(v+early131 (tune w))+half131+Windows.residual/w.lo)+floorQ/w.lo
def valid (w : Row) (p : ℚ) : Prop :=
  p ≤ Flex.budget w ∧ 0 ≤ hazard w p ∧ hazard w p ≤ 1/2 ∧ arg w p ≤ 1 ∧
  3*Alt131.c ≤ 5*rate w p ∧ Primary.allowance*bill w (rate w p) ≤ aim/2^127

theorem tunedG : OK .equal (tune tightG) ∧
    Primary.allowance*bill131 .equal (tune tightG) ≤ ordinary/2^127 := by
  unfold OK
  decide +kernel

theorem validRows (w : Row) (hw : w ∈ tightTable) : valid w (priceCap w) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold valid <;> decide +kernel

theorem bits : aim^100 ≤ 1/2 := by decide +kernel
#print axioms tunedG
#print axioms validRows
#print axioms bits
end Short2755.Primary.RootGame.Gain
