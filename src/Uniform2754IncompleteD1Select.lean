import Uniform2754IncompleteD1Pick
import Uniform2754IncompleteD1Bill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1
open _root_.Uniform2754.D1 (Checked)
variable {q t m L c : ℕ}

def hasPrices := Checked _root_.Uniform2754.D1.prices

/-- Numeric choices at a served row. A forest at length seven or eight can
only be selected if all its counts have a zero marker. -/
def useForest (pick : ℕ → Bool) (q L : ℕ) : Bool :=
  pick L && decide (1 ≤ L ∧ L ≤ 8 ∧ (L ≤ 6 ∨ q ≤ L))

theorem chooseCount (book : hasPrices) (M : ℕ → ℚ≥0) (m t : ℕ)
    {pick : ℕ → Bool} (live : useForest pick q L = true) (hi : q ≤ 28) (le : c ≤ q) :
    ∃ x : Charge m q L (Secondary.height t L) c,
      (c ≤ L → x.bill M = 0) ∧
      ∀ a ∈ _root_.Uniform2754.D1.prices, applies m L (Secondary.height t L) c a →
        x.bill M ≤ cost M q c a := by
  simp only [useForest,Bool.and_eq_true,decide_eq_true_eq] at live
  by_cases few : c ≤ L
  · exact ⟨unrated few,fun _ => rfl,fun _ _ _ => zero_le⟩
  have wid : (L:ℤ)*size (Secondary.height t L) ≤ 2048 :=
    (Secondary.width (by omega : L ≤ 36)).trans (by decide)
  obtain ⟨x,hx⟩ := cheapest book M live.2.1 (by omega)
    (min_le_right (35-t) _) (le.trans hi) wid m q
  exact ⟨x,fun h => (few h).elim,hx⟩

#print axioms chooseCount
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
