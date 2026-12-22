import Uniform2754LightTicketSupport
import Uniform2754LightTicketBill

/-! UNTESTED. A projected menu for a single row need not agree with
the full menu on any hit absent from the marked prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3000000

theorem SameTicketTags.amount {p r : Menu} (eq : SameTicketTags p r)
    (u b q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    prefixAmount q ordinary wild (ticketPrice u b q p) =
      prefixAmount q ordinary wild (ticketPrice u b q r) := by
  unfold prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_congr rfl fun s hs => ?_
  have h := (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * ticketPrice u b q p w) =
    (if n == 0 then 0 else n * ticketPrice u b q r w)
  rw [eq.price u b q w (Nat.lt_succ_of_le h.2.1) (Nat.lt_succ_of_le h.2.2.1)]

theorem TicketInputs.interior_eq (A : TicketInputs) (t : Fin 28) (b : ℕ)
    (lo : 0 < b) (hi : b < 7) (i : Fin 3) (r : Fin 3 → ℕ → Menu)
    (eq : SameTicketTags (A.menus i (6-b)) (r i (6-b))) :
    A.bill t b i.val = ({ A with menus := r } : TicketInputs).bill t b i.val := by
  simp only [TicketInputs.bill, autoBill, TicketInputs.ratio, dif_pos i.isLt, ticketRatio,
    if_neg (show b ≠ 7 by omega), if_neg (show b ≠ 0 by omega), eq.amount]

#print axioms TicketInputs.interior_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
