import PrefixCap
import SeventeenFinish
import NetCap
import NetMean
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide
namespace Prefix
open PrefixMean

theorem allocated (u : ℚ) (hu : 0 ≤ u) (z : Row → ℚ) (hz : compatible z)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    both w price + z w ≤ PrefixMean.limit w r + u*Net.high w := by
  obtain ⟨a,b,d,_⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left ((extendedFirst z).trans hp) a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr d)
  have upper := mul_le_mul_of_nonneg_left ((extendedLast z).trans later) (sub_nonneg.mpr b)
  have disc := discountFor (fun i => i.val ≤ 8) (by intros; omega) w r h (nineBound w r h)
  unfold AllRows.outside at side upper
  unfold nine at upper
  have credit := mul_le_mul_of_nonneg_left (Net.ratio w r h) hu
  unfold Net.reclaim at main upper side
  unfold PrefixMean.limit
  linarith only [credit,disc,hz w r h,main,side,upper]

open Gain
theorem compareAt {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + PrefixMean.limit w r)/2^127)
    (he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*fee w)
    (p : ℚ) (y : ℕ) (f : ℕ → Fin 5 → ℚ) (out residual : I → ℚ)
    (hf : ∀ i j, 0 ≤ f i j) (hu : p ≤ uniform y f)
    (hr : Alt131.Bucket.rectangle f ≤ a.tape.ev out)
    (ho : ∀ i, out i ≤ upper a w residual i) (hs : a.tape.ev residual ≤ leftOver q) :
    p ≤ q*(1/2^127) := by
  obtain ⟨op,prior,nn,small,ar,wk,co⟩ := PrefixMean.valid w r h
  have lo : (start w).lo ≤ q := by
    rcases l with l|rfl
    · exact prior.trans l
    · exact low
  have st : a.tape.cost q ≤ q*v w r := by
    apply strongAt a.tape op lo _ nn small ar
    unfold risk Gain.hazard
    rw [sub_add_cancel]
    exact mean
  have hm : a.tape.ev (main a) ≤ tier*(q*v w r)+2/2^160 := by
    have weak := mul_le_mul_of_nonneg_left a.weakMean (Nat.cast_nonneg q)
    have b := mul_le_mul_of_nonneg_left wk (Nat.cast_nonneg q : 0 ≤ (q:ℚ))
    unfold main
    rw [add,add,mul,mul]
    unfold Tape.cost at st
    unfold tier
    linarith only [st,weak,b,a.deadMean]
  rw [quotient] at hu
  apply (viaRectangle y f hf hu (hr.trans ((mono a.tape.toLaw ho).trans
    (RootGame.average a (w:=w) hs)))).trans
  calc
    _ ≤ Primary.allowance*(q*costAt w r) :=
      mul_le_mul_of_nonneg_left (composeAt op lo hm he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*costAt w r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms allocated
#print axioms compareAt
end Prefix
end
end Short2755.Primary.RootGame.CellChoice
