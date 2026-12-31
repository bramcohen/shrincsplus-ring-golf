import Uniform2752FinalPWindowOffset
import Uniform2754HeaderPWindows
import Uniform2754DrawPrice
import Alias29Moment
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOff
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def risk (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
 Alt131.c + availableOff P (D w) (F w) L cap heavy lin w r/2^127 - floorQ
def x (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
 ((PrefixMean.start w).lo:ℚ)*risk P D F L cap heavy lin w r*(1+2*risk P D F L cap heavy lin w r)
def v (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
 floorQ+(1-l6 (x P D F L cap heavy lin w r))/(PrefixMean.start w).lo
def costAt (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ) (w : Row) (r : ℚ) := biasFactor *
 (tier*(v P D F L cap heavy lin w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo
def ValidAtOff (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ) : Prop :=
 ∀ (w : Row) (r : ℚ), (w,r) ∈ AllRows.rows →
   0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
   0 ≤ risk P D F L cap heavy lin w r ∧ risk P D F L cap heavy lin w r ≤ 1/2 ∧
   x P D F L cap heavy lin w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v P D F L cap heavy lin w r ∧
   Primary.allowance*costAt P D F L cap heavy lin w r ≤ 1/2^127
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOff
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide
namespace PrefixP
open Prefix PrefixMean
open Gain
theorem funded2754Off (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin : ℚ)
  (hv : Alias29.Draw2754P.FundedOff.ValidAtOff P D F L cap heavy lin)
  {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
  (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (low : 380688 ≤ q)
  (l : w.lo ≤ q ∨ w = tightG)
  (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
    Alias29.Draw2754P.availableOff P (D w) (F w) L cap heavy lin w r/2^127)
  (he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*fee w)
  (p : ℚ) (pay : p ≤ a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) :
  loaded q p ≤ q*(1/2^127) := by
 obtain ⟨op,prior,nn,small,ar,wk,co⟩ := hv w r h
 have lo : (PrefixMean.start w).lo ≤ q := by
  rcases l with l|rfl
  · exact prior.trans l
  · exact low
 have st : a.tape.cost q ≤ q*Alias29.Draw2754P.FundedOff.v P D F L cap heavy lin w r := by
  apply strongAt a.tape op lo _ nn small ar
  unfold Alias29.Draw2754P.FundedOff.risk
  rw [sub_add_cancel]
  exact mean
 have ht := mul_le_mul_of_nonneg_left st (by decide +kernel : 0 ≤ tier)
 refine ((increasing q) pay).trans ?_
 unfold loaded
 rw [show combined131 q (tier * (a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) +
      2/2^160) 0 =
      combined131 q (tier*a.tape.cost q+2/2^160) (a.tape.ev (terminalCost a.count.n w a.earlyScore))
      by unfold combined131; ring]
 calc
  _ ≤ Primary.allowance*(q*Alias29.Draw2754P.FundedOff.costAt P D F L cap heavy lin w r) :=
    mul_le_mul_of_nonneg_left (composeAt op lo (add_le_add ht (le_refl (2/2^160))) he) (by unfold Primary.allowance; positivity)
  _ = q*(Primary.allowance*Alias29.Draw2754P.FundedOff.costAt P D F L cap heavy lin w r) := by ring
  _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms funded2754Off
end PrefixP
end
end Short2755.Primary.RootGame.CellChoice
