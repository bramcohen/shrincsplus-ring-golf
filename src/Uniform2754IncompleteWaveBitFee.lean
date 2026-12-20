import Uniform2754IncompleteWaveRankBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots blocks)
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
namespace Slip

def siteFee : Slip n → Finset (Fin n) → ℚ≥0
  | .empty, _ => 1
  | .pick t X, R => t.fixedFee X R
  | .side _ u, R | .scale _ u, R => u.siteFee R
  | .pair u v, R => u.siteFee (R ∩ u.names) * v.siteFee (R ∩ v.names)

theorem fixedEq (z : Slip n) (R : Finset (Fin n)) : z.fixed R = z.weight * z.siteFee R := by
  induction z generalizing R with
  | empty | pick => simp [fixed,weight,siteFee]
  | side c u ih => exact ih R
  | scale c u ih => rw [fixed,ih,weight,siteFee,mul_assoc]
  | pair u v ih jh =>
    rw [fixed,ih,jh,weight,siteFee]
    ring

end Slip
namespace Leg
variable (l : Leg n)

def bitFee (B : ℕ) :=
  wordBits (filterPrice every) ∅ 0 l.u.centers l.u.fresh l.u.x *
    (l.z.siteFee l.c.reused : ℚ) * (↑(blocks B).ret : ℚ)^l.c.ordinary.card

def runMasks (B : ℕ) :=
  ∑ j ∈ range (waveSpec B).count, comparisonPrice (waveSpec B) j l.u.owners l.u.x

theorem feeEq (B : ℕ) (p : ℚ≥0) :
    (l.fee B p : ℚ) = l.runMasks B * l.z.weight * l.bitFee B * p := by
  unfold fee stageFee recordFee
  rw [Slip.fixedEq]
  push_cast
  rw [show (namedRun (waveSpec B) l.u.centers l.u.fresh l.u.x : ℚ) =
    runPrice (waveSpec B) l.u.centers l.u.fresh l.u.x from rfl,runPrice,l.u.split.1]
  unfold runMasks bitFee
  ring

end Leg
namespace Itinerary
variable (i : Itinerary n)

def terminalBits (R : Roots) :=
  let p := rates R 0 0 0
  let K := i.last.c.I
  let S := i.last.c.Z
  wordBits p ∅ 0 K i.x.arrivals i.x.runs * (rowFee p i.x.repairs ∅ i.x.shape *
    (wordBits p ∅ 4 (i.x.next K) i.y.arrivals i.y.runs * (rowFee p i.y.repairs ∅ i.y.shape *
      tailBill (finish p) (i.y.next (i.x.next K)) (i.y.remaining (i.x.remaining S)) ∅)))

theorem terminalEq (R : Roots) :
    (i.last.endFee R i.x i.y : ℚ) =
      maskPrice i.at36 i.x.runs * maskPrice i.at40 i.y.runs * i.terminalBits R := by
  let p := rates R 0 0 0
  change i.x.bill p 0 i.last.c.I ∅ (lastBill p 4 (finish p) (i.x.next i.last.c.I)
    (i.x.remaining i.last.c.Z) ∅ i.y) = _
  simp only [p,Entry.bill,lastBill,runBill,at36,at40,terminalBits]
  ring

def bitFee (R : Roots) (B : ℕ) :=
  (if B = 28 then i.first.bitFee 28 else 1) * (i.last.bitFee 32 * i.terminalBits R)

theorem priceEq (R : Roots) {B : ℕ} (branch : B = 28 ∨ B = 32) :
    (i.price R B : ℚ) = i.maskCost B * i.weight B * i.bitFee R B := by
  have one : i.first.runMasks 28 = midPrice i.first.u.owners i.first.u.x := rfl
  have two : i.last.runMasks 32 = maskPrice i.last.u.owners i.last.u.x := rfl
  rcases branch with rfl|rfl
  · simp only [price,if_true,Leg.closeFee,Leg.feeEq,terminalEq,one,two,maskCost,weight,
      bitFee,NNRat.cast_mul]
    ring
  simp only [price,show ¬32 = 28 by decide,if_false,Leg.closeFee,Leg.feeEq,terminalEq,two,
    maskCost,weight,bitFee]
  ring

#print axioms priceEq
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
