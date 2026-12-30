import HeavySiteLedger2752
import Uniform2752InteriorBandPhysicalBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites
variable (L : Layout X) (R : Slot → Root X) (y : X)

structure Offers (t : Slot) : Prop where
  support : ∀ x, x ∉ L.model.sitesOf t → (R t).a x = 0
  donor : ∀ x ∈ L.model.sitesOf t, (R t).a x ≤ L.donor x
  edge : ∀ x ∈ L.model.sitesOf t,
    (R t).edge x y * 2048 ≤ excess (L.atSite x) (L.atSite y)

def payment (t : Slot) :=
  ∑ x ∈ L.model.sitesOf t, L.donor x * rate (L.atSite x) (L.atSite y)

theorem slot_bound (t : Slot) (h : Offers L R y t) :
    (∑ x, (R t).a x * (R t).edge x y) * 2048 ≤ payment L y t := by
  rw [sum_mul,← sum_subset (subset_univ (L.model.sitesOf t)) (fun x _ out =>
    by rw [h.support x out,zero_mul,zero_mul])]
  refine sum_le_sum fun x hx => ?_
  rw [mul_assoc]
  exact mul_le_mul (h.donor x hx) ((h.edge x hx).trans (rate_bound _ _))
    (mul_nonneg ((R t).hd x y) (by norm_num)) (L.donor0 x)

theorem list_bound (ts : List Slot) (nd : ts.Nodup) (h : ∀ t ∈ ts, Offers L R y t) :
    increments (ts.map R) y * 2048 ≤ ∑ t ∈ ts.toFinset, payment L y t := by
  induction ts with
  | nil => simp [increments]
  | cons t ts ih =>
    obtain ⟨out,no⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using out)]
    simp only [increments,List.map_cons,List.sum_cons]
    change ((∑ x, (R t).a x * (R t).edge x y) + increments (ts.map R) y) * 2048 ≤ _
    rw [add_mul]
    exact add_le_add (slot_bound L R y t (h t (by simp)))
      (ih no (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem two_pass (pre post : List (Root X)) (ts : List Slot)
    (eq : pre ++ post = ts.map R) (nd : ts.Nodup) (skip : L.first ∉ ts)
    (h : ∀ t ∈ ts, Offers L R y t) :
    (increments pre y + increments post y) * 2048 ≤ L.transport ts.toFinset L.donor y := by
  have g := list_bound L R y ts nd h
  rw [← eq] at g
  unfold Layout.transport
  rw [erase_eq_of_notMem (by simpa using skip : L.first ∉ ts.toFinset)]
  simpa only [increments,List.map_append,List.sum_append,payment] using g
end Ledger

#print axioms Ledger.slot_bound
#print axioms Ledger.list_bound
#print axioms Ledger.two_pass
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
