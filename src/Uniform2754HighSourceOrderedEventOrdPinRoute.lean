import Uniform2754HighSourceOrderedEventOrdPinDay

/-! Off-diagonal transport to the day-eleven column. Capacities may
include a multiplier for late dates. Only the base schedule is used to
price the chosen family, whose other slices are empty. -/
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

def BasePair (D : Schedule) : Prop :=
  sh u ∈ D.rootKid 11 ∧ ForestMass.orph R e 11 u ≤ D.orph 11 u ∧
  ((1 + B 11 : ℚ) : ℝ) ≤ D.B 11 ∧ 1438/100000 ≤ D.w 11

variable {N : ℕ}
local notation "Z" => sink N u
local notation "J" => jointCharge h path

include hp in
theorem anchor_price (D : Schedule) (hD : BasePair h path D)
    (hN : 11 ≤ N) (n : ℕ) :
    J Z ≤ D.mass (readDay Z) (n+2) 9 ∅ := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg rateOK hB (table_nonneg rateOK hA hB 46)
  obtain ⟨_,_,hu,hz⟩ := pair_geometry h path hp
  obtain ⟨hd,ho,hb,hw⟩ := hD
  refine sink_pays D n u ?_ he hB hN hu hz hd ho hb ((pair_bearing h path hp).trans hw)
  intro a
  unfold fullRoots
  split
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl rfl

def routed (cap : Family N → ℝ) : Family N → Family N → ℝ :=
  W J cap (fun _ => Z)

include hp in
theorem routed_bounds (D : Schedule) (hD : BasePair h path D) (hN : 11 ≤ N)
    (n : ℕ) (cap : Family N → ℝ)
    (residual : ∑ y ∈ (middle R N (n+2)).erase Z, excess J cap y ≤
      cap Z - D.mass (readDay Z) (n+2) 9 ∅) :
    (∀ y ∈ middle R N (n+2), J y ≤ ∑ z ∈ middle R N (n+2), routed h path cap y z) ∧
    (∀ z ∈ middle R N (n+2), ∑ y ∈ middle R N (n+2), routed h path cap y z ≤ cap z) := by
  obtain ⟨hx,hy,_⟩ := pair_geometry h path hp
  have hz := sink_mem (n:=n+2) hN (by omega) R u hx hy
  have ha := anchor_price h path hp D hD hN n
  have hs := (sum_nonneg (fun y (_ : y ∈ (middle R N (n+2)).erase Z) =>
    show 0 ≤ excess J cap y from le_max_right _ _)).trans residual
  exact ⟨fun _ hy' => (row J cap (fun _ => Z) hy' hz).ge,
    anchor J cap hz (ha.trans (sub_nonneg.mp hs)) (residual.trans (sub_le_sub_left ha _))⟩

#print axioms anchor_price
#print axioms routed_bounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
