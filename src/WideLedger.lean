import WideAllowance
namespace Short2755.Primary.FullGuard
open Finset TrioCross RootGame.AllRows
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure WideInputs : Prop where
  u : TrioCross.cap 6 (fullScore 6 keep) 31122398 6047846323
  v : TrioCross.cap 7 (fullScore 7 keep) 56690458 10687364659
  w : TrioCross.cap 8 (fullScore 8 keep) 101305099 18520534825
  h6 : wideEarlyGoal 6
  h7 : wideEarlyGoal 7
  h8 : wideEarlyGoal 8

def wideCross :=
  (∑ i ∈ others, interactions i) + (27117961/10^12 + (three fourthEarlier + 626981/10^9))

theorem replaceWide
    (h : WideInputs) :
    (∑ i ∈ range13, interactions i) ≤ wideCross := by
  rw [regroup,wideCross,←exactInteractions,←exactInteractions,←exactInteractions]
  have hk : keep = lawTrim := rfl
  have bound : three mixed ≤ 27117961/10^12 + three (fullEarlier keep) := by
    have fee := threeFull keep h.u h.v h.w
    unfold three
    rw [splitInteractions,splitInteractions,splitInteractions,
        ←exactAmount,←exactAmount,←exactAmount]
    linarith only [fee]
  rw [hk] at bound
  exact add_le_add le_rfl (bound.trans (add_le_add le_rfl (wideChargeEarly h.h6 h.h7 h.h8)))

#print axioms replaceWide
end
end Short2755.Primary.FullGuard

namespace Short2755.Primary.RootGame.Recover
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

theorem finishWide
    (h : FullGuard.WideInputs) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (d : Fin 31 → ℚ)
    (priced : ∀ i ∈ range13, ∃ r : FullGuard.Prices i, FullGuard.diagonal i r ≤ d i)
    (budget : outside range13 z + (∑ i ∈ range13, d i) +
      FullGuard.wideCross +
      (∑ i ∈ range13, FullGuard.repairLedger i) ≤ 10704/10^6)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
        (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
        (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
        Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
        Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b) :
    p ≤ q * (Gain.aim/2^127) := by
  apply finishFromLedger q lo hi p z pos hz hm d priced _ game
  exact le_trans (add_le_add (add_le_add le_rfl (FullGuard.replaceWide h)) le_rfl) budget

#print axioms finishWide
end
end Short2755.Primary.RootGame.Recover
