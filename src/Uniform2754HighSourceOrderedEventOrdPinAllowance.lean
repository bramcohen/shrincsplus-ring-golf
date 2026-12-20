import Uniform2754HighSourceOrderedEventOrdPinRoute
import Uniform2754HighSourceOrderedEventOrdPinOverflow

/-! Combine the transport with an additive allowance on its receiving column. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
local notation "u" => pairSite h path

variable {N : ℕ}
local notation "Z" => sink N u
local notation "J" => jointCharge h path

include hp in
theorem late_le_allowance (D : Schedule) (hD : BasePair h path D)
    (hN : 11 ≤ N) (h46 : N ≤ 46) (n : ℕ) (cap : Family N → ℝ)
    {L K T : ℝ} (total : ∑ y ∈ middle R N (n+2), cap y ≤ K)
    (residual : ∑ y ∈ (middle R N (n+2)).erase Z, excess J cap y ≤
      cap Z - D.mass (readDay Z) (n+2) 9 ∅ + L)
    (tail : ∑ y ∈ RunChain.tail R N (10+(n+2)), J y ≤ T)
    (fit : K + L + T ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  obtain ⟨hx,hy,_⟩ := pair_geometry h path hp
  have hz := sink_mem (n:=n+2) hN (by omega) R u hx hy
  have ha := anchor_price h path hp D hD hN n
  have ho := overflow_sum J cap hz (residual.trans
    (add_le_add_left (sub_le_sub_left ha _) _))
  apply late_le h path hp h46
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty (10+(n+2))) J]
  exact (add_le_add (ho.trans (add_le_add_left total _)) tail).trans fit

#print axioms late_le_allowance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
