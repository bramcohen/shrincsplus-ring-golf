import Uniform2754HeaderWindows
namespace Short2755.Primary.RootGame.Alias29.Draw2754.Funded
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def risk (w : Row) (r : ℚ) := Alt131.c + available w r/2^127 - floorQ
def x (w : Row) (r : ℚ) := ((PrefixMean.start w).lo:ℚ)*risk w r*(1+2*risk w r)
def v (w : Row) (r : ℚ) := floorQ+(1-l6 (x w r))/(PrefixMean.start w).lo
def costAt (w : Row) (r : ℚ) := biasFactor *
  (tier*(v w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

theorem valid (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧ 0 ≤ risk w r ∧ risk w r ≤ 1/2 ∧
    x w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v w r ∧
    Primary.allowance*costAt w r ≤ 1/2^127 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms valid
end
end Short2755.Primary.RootGame.Alias29.Draw2754.Funded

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


open Gain
theorem funded2754 {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      Alias29.Draw2754.available w r/2^127)
    (he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*fee w)

    (p : ℚ) (pay : p ≤ a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) :
    loaded q p ≤ q*(1/2^127) := by
  obtain ⟨op,prior,nn,small,ar,wk,co⟩ := Alias29.Draw2754.Funded.valid w r h
  have lo : (PrefixMean.start w).lo ≤ q := by
    rcases l with l|rfl
    · exact prior.trans l
    · exact low
  have st : a.tape.cost q ≤ q*Alias29.Draw2754.Funded.v w r := by
    apply strongAt a.tape op lo _ nn small ar
    unfold Alias29.Draw2754.Funded.risk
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
    _ ≤ Primary.allowance*(q*Alias29.Draw2754.Funded.costAt w r) :=
      mul_le_mul_of_nonneg_left (composeAt op lo (add_le_add ht (le_refl (2/2^160))) he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*Alias29.Draw2754.Funded.costAt w r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms funded2754
end Prefix
end
end Short2755.Primary.RootGame.CellChoice
