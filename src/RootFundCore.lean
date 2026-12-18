import RootSmallAll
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


def loaded (q : ℕ) (p : ℚ) := Primary.allowance*combined131 q (tier*p+2/2^160) 0

theorem increasing (q : ℕ) : Monotone (loaded q) := by
  intro x y h
  unfold loaded combined131
  have ht : 0 ≤ tier := by decide +kernel
  have ha : 0 ≤ Primary.allowance := by decide +kernel
  have hb : 0 ≤ biasFactor := by decide +kernel
  gcongr

open Gain
theorem funded {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      (cost (target .equal w) .equal - Flex.budget w + PrefixMean.limit w r)/2^127)
    (he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*fee w)

    (p : ℚ) (pay : p ≤ a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) :
    loaded q p ≤ q*(1/2^127) := by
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

  have ht := mul_le_mul_of_nonneg_left st (by decide +kernel : 0 ≤ tier)
  refine ((increasing q) pay).trans ?_
  unfold loaded
  rw [show combined131 q (tier * (a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) +
         2/2^160) 0 =
       combined131 q (tier*a.tape.cost q+2/2^160) (a.tape.ev (terminalCost a.count.n w a.earlyScore))
       by unfold combined131; ring]
  calc
    _ ≤ Primary.allowance*(q*costAt w r) :=
      mul_le_mul_of_nonneg_left (composeAt op lo (add_le_add ht (le_refl (2/2^160))) he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*costAt w r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms funded
end Prefix
end
end Short2755.Primary.RootGame.CellChoice
