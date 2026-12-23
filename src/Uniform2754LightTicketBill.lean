import Uniform2754LightTicketRatio
import Uniform2754LightAutoUnits

/-! UNTESTED. Compute the invoice from the checked prefix amounts.
All 24 rational rows, their integer units and the load ceiling come
from the same source data. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 2200000

structure TicketInputs where
  first : Window → ℕ
  menus : Fin 3 → ℕ → Menu
  ordinary : Fin 3 → ℕ → Window → ℕ
  wild : Fin 3 → ℕ → ℕ → ℕ

namespace TicketInputs

def ratio (A : TicketInputs) (t : Fin 28) (b j : ℕ) : ℕ × ℕ :=
  if hj : j < 3 then
    let i : Fin 3 := ⟨j,hj⟩
    ticketRatio (Event.width i) (t.val+1) A.first (A.menus i) (A.ordinary i) (A.wild i) b
  else (0,1)

def bill (A : TicketInputs) (t : Fin 28) := autoBill (A.ratio t) (billWeight t)

def total (A : TicketInputs) (t : Fin 28) :=
  ((List.range 24).map fun j => (A.bill t (j/3) (j%3)).2).sum

def ceiling (A : TicketInputs) (t : Fin 28) := (A.total t + 10^6 - 1) / 10^6

theorem checked (A : TicketInputs) (t : Fin 28) :
    checkedUnits (A.bill t) (billWeight t) (A.ceiling t) = true := by
  refine checkedUnits_auto (A.ratio t) (billWeight t) (A.ceiling t) ?_ ?_ ?_
  · intro b j hb hj
    rw [ratio, dif_pos hj]
    exact ticketRatio_pos ⟨j,hj⟩ (t.val+1) A.first (A.menus ⟨j,hj⟩)
      (A.ordinary ⟨j,hj⟩) (A.wild ⟨j,hj⟩) b hb
  · intro j hj
    rw [billWeight, dif_pos hj]
    exact (Load.commonPrice (⟨j,hj⟩ : Fin 3) t * Load.unitCap ⟨j,hj⟩ * 10^6).den_pos
  · exact ceil_mul_ge (A.total t) (10^6) (by decide)

theorem charges (A : TicketInputs) (t : Fin 28) (i : Fin 3) (a : ℕ) (ha : a < 8) :
    ticketCharge (Event.width i) (t.val+1) A.first (A.menus i)
      (fun r => (A.bill t (7-r) i.val).1) (A.ordinary i) (A.wild i) a = true := by
  have eq : (fun r => (A.bill t (7-r) i.val).1) =
      fun r => ticketRatio (Event.width i) (t.val+1) A.first (A.menus i)
        (A.ordinary i) (A.wild i) (7-r) := by
    funext r
    change A.ratio t (7-r) i.val = _
    rw [ratio, dif_pos i.isLt]
  rw [eq]
  exact ticketCharge_ratio _ _ _ _ _ _ a ha

private theorem mapped_bound (f g : ℕ → ℕ) (xs : List ℕ)
    (bound : ∀ j ∈ xs, f j ≤ g j) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bound j (by simp))
      (ih (fun k hk => bound k (List.mem_cons.mpr (Or.inr hk))))

/-- In particular, load three needs no prefix reduction at stage seven. -/
theorem bill_seven_zero (A : TicketInputs) (t : Fin 28) (i : Fin 3)
    (zero : A.first = fun _ => 0) : (A.bill t 7 i.val).2 = 0 := by
  have amount (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
      prefixAmount q ordinary wild (fun _ => 0) = 0 := by
    simp [prefixAmount, Later.amountAt, _root_.Uniform2754.LightCost.sumTo_eq_range]
  have num : (A.ratio t 7 i.val).1 = 0 := by
    rw [ratio, dif_pos i.isLt, zero]
    exact amount (t.val+1) (A.ordinary i 6) (A.wild i 6)
  have rounded (d : ℕ) : (d-1) / d = 0 := by
    cases d with
    | zero => rfl
    | succ d => exact Nat.div_eq_of_lt (by omega)
  simp only [bill, autoBill, leastUnit, num, zero_mul, zero_add, rounded]

#print axioms bill_seven_zero

/-- Checking one supplied unit cap only requires the cross product.
This also works when the menu comes from cached tags. -/
theorem bill_le_of_rowOk (A : TicketInputs) (t : Fin 28) (b i cap : ℕ)
    (ok : rowOk (A.ratio t b i) (billWeight t i) (stagePair b) cap = true) :
    (A.bill t b i).2 ≤ cap := by
  simp only [rowOk, decide_eq_true_eq] at ok
  change leastUnit (A.ratio t b i) (billWeight t i) (stagePair b) ≤ cap
  rw [leastUnit, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ok.1, Nat.succ_mul]
  obtain ⟨hd, hcap⟩ := ok
  omega

#print axioms bill_le_of_rowOk

/-- Check each of the eight stages at each width separately.
Only the 24 supplied integers enter the last rounding step. -/
theorem ceiling_of_rows (A : TicketInputs) (t : Fin 28) (r : ℕ → ℕ → ℕ) (cap : ℕ)
    (rows : ∀ b < 8, ∀ i < 3, (A.bill t b i).2 ≤ r b i)
    (totalCap : ((List.range 24).map fun j => r (j/3) (j%3)).sum ≤ cap * 10^6) :
    A.ceiling t ≤ cap := by
  have h : A.total t ≤ cap * 10^6 := by
    refine le_trans (mapped_bound (fun j => (A.bill t (j/3) (j%3)).2)
      (fun j => r (j/3) (j%3)) (List.range 24) ?_) totalCap
    intro j hj
    rw [List.mem_range] at hj
    exact rows (j/3) (by omega) (j%3) (by omega)
  rw [ceiling, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide : 0 < 10^6), Nat.succ_mul]
  omega

#print axioms ceiling_of_rows
#print axioms checked
#print axioms charges
end TicketInputs

open Finset
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open _root_.Uniform2754.LightRecordCases
set_option maxHeartbeats 3200000

/-- Apply the ticket bill before any storage of grouped prefix counts. -/
theorem unpacked_load (D : Books) (good : Correct D) (cuts : Thresholds) (t : Fin 28)
    (ht : 2 < t.val+1) (ok : Reuse.Check D cuts t)
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (check : checkedUnits bill (billWeight t) ceiling = true)
    (events : ∀ i : Fin 3, ∀ a < 8,
      (∑ d : Fin 4, slicedEvent 5 D gridUnit i (t.val+1) (cuts i t).1 (cuts i t).2 d a) ≤
        recordBound (fun j r => (bill (7-r) j.val).1) i a) :
    measured t ≤ (ceiling : ℚ) / 10^9 := by
  let x := fun (i : Fin 3) (a : ℕ) => (bill (7-a) i.val).1
  let cost := fun (i : Fin 3) (a : ℕ) =>
    (Load.commonPrice i t * Load.unitCap i * 10^6) * recordBound x i a
  obtain ⟨rows, budget⟩ := checkedUnits_sound bill (billWeight t) ceiling check
  refine (loadUpper D good cuts t ok).trans ?_
  rw [byStage]
  refine le_trans ?_ (total_le_ceiling cost (fun b i => (bill b i).2) ceiling ?_ budget)
  · refine sum_le_sum fun a ha => ?_
    refine (hybridStageBound 5 D cuts t a).trans ?_
    rw [← slicedStageEq 5 D cuts t a (by decide), slicedStage, if_neg (not_le.mpr ht), sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    have cp : 0 ≤ Load.commonPrice i t := by unfold Load.commonPrice Load.common; positivity
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (events i a (mem_range.mp ha)) (Load.capPos i)) cp
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 10^6)) ?_
    unfold cost x
    ring
  · intro i a ha
    unfold cost
    rw [billWeight_eq t i]
    exact rows i a ha

#print axioms unpacked_load
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
