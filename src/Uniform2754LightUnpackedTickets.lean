import Uniform2754LightUnpackedInterior
import Uniform2754LightTicketBudget

/-! UNTESTED. Large loads use the measured invoice. At tickets zero
and seven the sliced events agree with the original flight. At all
six interior tickets use the original counts before compression. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open _root_.Uniform2754.LightRecordCeiling
open _root_.Uniform2754.LightRecordCases

theorem unpacked_end (D : Books) (i : Fin 3) (q e t a : ℕ)
    (hq : q ≤ 28) (edge : a = 0 ∨ a = 7) :
    (∑ d, slicedEvent 5 D gridUnit i q e t d a) ≤
      ∑ d, finalTicket D gridUnit i q e t d a := by
  refine sum_le_sum fun d _ => ?_
  have same : Reuse.flight D gridUnit i q e t d a =
      slicedEvent 5 D gridUnit i q e t d a := by
    unfold Reuse.flight
    exact if_pos edge
  have eq := (Reuse.Later.ticketEq D gridUnit i q e t d a hq).trans same
  exact eq.symm.le.trans (Reuse.Later.finalTicketBound D gridUnit i q e t d a)

theorem TicketInputs.joined_unpacked (A : TicketInputs) (t : Fin 28) (lo : 19 ≤ t.val)
    (cuts : Thresholds) (ok : Reuse.Check grid cuts t) (Z : Bool → Window → ℕ)
    (first : FirstSource (t.val+1) A.first) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (A.menus i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1)
      (A.menus i (m+1)) (A.menus i m))
    (prefixes : ∀ i : Fin 3, ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j)
      (A.ordinary i j) (A.wild i j) = true) :
    joined t ≤ (A.ceiling t : ℚ) / 10^9 := by
  rw [joined_large t lo]
  refine unpacked_load grid validated cuts t (by omega) ok (A.bill t) (A.ceiling t) (A.checked t) ?_
  let x := fun (i : Fin 3) (a : ℕ) => (A.bill t (7-a) i.val).1
  have pos := checkedUnits_pos (A.checked t)
  have hq : t.val+1 ≤ 28 := by omega
  refine bound_of_cases (fun i a => ∑ d, slicedEvent 5 grid gridUnit i (t.val+1)
    (cuts i t).1 (cuts i t).2 d a) x ?_ ?_ ?_
  · intro i
    refine (unpacked_end grid i _ _ _ 0 hq (Or.inl rfl)).trans ?_
    refine firstTicket_record grid i _ _ _ A.first first (x i 0) (pos i 0 (by decide)) ?_
    have h := A.charges t i 0 (by decide)
    rw [ticketCharge, if_pos rfl, decide_eq_true_eq] at h
    exact (Nat.mul_le_mul_right _ (firstNumerator_prefix grid i (t.val+1)
      (cuts i t).1 (cuts i t).2 A.first (A.ordinary i 6) (A.wild i 6) (prefixes i 6 le_rfl))).trans h
  · intro i a ha ha6
    refine unpacked_interior grid i _ _ _ a ha ha6 (A.menus i (a-1)) hq
      (chain_of_terminal (i := i) (p := A.menus i) terminal (price i) (step i) (a-1) (by omega))
      (x i a) (pos i a (by omega)) ?_
    have h := A.charges t i a (by omega)
    rw [ticketCharge, if_neg (show a ≠ 0 by omega), if_neg (show a ≠ 7 by omega),
      decide_eq_true_eq, show ticketPrice (Event.width i) (7-a) (t.val+1) (A.menus i (a-1)) =
        recordPrice (Event.width i) (7-a) (t.val+1) (A.menus i (a-1)) from
          funext (ticketPrice_eq _ _ _ _)] at h
    exact (Nat.mul_le_mul_right _ (interiorNumerator_prefix (Event.width i) (7-a)
      (t.val+1) (A.menus i (a-1)) _ (A.ordinary i (7-a-1)) (A.wild i (7-a-1))
      (prefixes i (7-a-1) (by omega)))).trans h
  · intro i
    refine (unpacked_end grid i _ _ _ 7 hq (Or.inr rfl)).trans ?_
    have hu : Event.width i ≤ 64 := by fin_cases i <;> decide
    refine rootTicket_record grid i _ _ _ (A.menus i 6) hu hq
      (chain_of_terminal (i := i) (p := A.menus i) terminal (price i) (step i) 6 (by decide))
      (x i 7) (pos i 7 (by decide)) ?_
    have h := A.charges t i 7 (by decide)
    rw [ticketCharge, if_neg (by decide : (7:ℕ) ≠ 0), if_pos rfl, decide_eq_true_eq, ticketRoot_eq] at h
    exact h

#print axioms TicketInputs.joined_unpacked

/-- Read the actual grid state for every prefix. Small loads reuse
the saved proof and large loads never pack a column. -/
theorem TicketInputs.joined_grid (t : Fin 28) (lo : 2 ≤ t.val)
    (cuts : Thresholds) (L : Window → ℕ) (p : Fin 3 → ℕ → Menu) (Z : Bool → Window → ℕ)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (saved : t.val ≤ 18 → cuts = settingsAt t)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t) :
    joined t ≤ ((TicketInputs.ofGrid t cuts L p).ceiling t : ℚ) / 10^9 := by
  by_cases small : t.val ≤ 18
  · exact TicketInputs.joined_le lo (TicketInputs.valid_ofGrid t cuts L p Z
      first terminal price step saved flight (fun h => False.elim (by omega)))
  refine TicketInputs.joined_unpacked (TicketInputs.ofGrid t cuts L p) t (by omega)
    cuts (flight (by omega)) Z first terminal price step ?_
  intro i j _ k _
  simp only [prefixSlice, List.all_eq_true, decide_eq_true_eq]
  intro x _ y _ z _ a _ b _ c _
  exact le_rfl

#print axioms TicketInputs.joined_grid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
