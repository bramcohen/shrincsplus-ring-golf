import Uniform2752InteriorBandPhysicalBill
import Uniform2752InteriorHistoryWindow
import Uniform2752InteriorBandFreshBasic
import Uniform2752InteriorBandExclusion

/-! Keep the entire numerical first allowance when pricing ordinary
transport. It pays both the quote and the separate exit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : Layout ι} {f : Frame}
    {I : Inputs} {K : Consts} {triple : Bool}

theorem split_fee (j : I.j = f.t.val) (table : I.direct = allowances triple)
    (y : Site) :
    directFee I y.role.date =
      (if f.window y then f.quote triple y else 0) + exitUnit triple (f.offset y) := by
  have win : (I.j + 10 ≤ y.role.date ∧ y.role.date ≤ I.j + 19) ↔ f.window y := by
    unfold window offset
    omega
  unfold directFee
  simp only [win]
  by_cases h : f.window y
  · rw [if_pos h,if_pos h,← allowance_quote f triple y h.1 h.2,table,j]
    rfl
  · have no : ¬(12 ≤ f.offset y ∧ f.offset y < (if triple then 14 else 18)) := by
      unfold window at h
      split <;> omega
    rw [if_neg h,if_neg h,exitUnit,if_neg no,add_zero]

theorem ordinary_transport {A R : Finset Slot} (left : ∀ t ∈ A, t < L.first)
    (right : ∀ t ∈ R, L.first < t) (y : ι) :
    (∑ t ∈ A, L.model.Δ t y) + (∑ t ∈ R, L.model.Δ t y) ≤
      L.transport (A ∪ R) L.donor y := by
  have dis : Disjoint A R := disjoint_left.mpr fun t ha hr => (left t ha).not_ge (right t hr).le
  have out : L.first ∉ A ∪ R := fun h => (mem_union.mp h).elim
    (fun ha => lt_irrefl _ (left _ ha)) (fun hr => lt_irrefl _ (right _ hr))
  have bound := L.incoming (A ∪ R) L.donor y (fun _ _ _ _ => le_rfl)
  rwa [Layout.firstFee,if_neg out,zero_add,sum_union dis] at bound

def localBase (I : Inputs) (triple : Bool) (s : ℕ) (z : Bool) (d : ℕ) : ℚ :=
  max (value (basic I.u I.q s) - d) 0 + (extra I s z : ℚ) + exitUnit triple (s-I.j)

theorem live_budget {A R : Finset Slot} (left : ∀ t ∈ A, t < L.first)
    (right : ∀ t ∈ R, L.first < t) (j : I.j = f.t.val) (table : I.direct = allowances triple)
    (pos : Positive K I) (y : ι) (s b flag d : ℕ) (z : Bool) (v : List (List ℕ))
    (date : (L.atSite y).role.date = s) (live : 1024 < I.u * 2^s) (small : d < I.q)
    (transport : L.transport (A ∪ R) L.donor y ≤
      (fast (I.tables z) z (incoming v s b flag z) : ℚ) / K.alpha) :
    localBase I triple s z d + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ (site K I v s b flag z : ℚ) / K.u - d := by
  have fee := split_fee j table (L.atSite y)
  unfold offset at fee
  rw [date,← j] at fee
  have db : (d : ℚ) ≤ value (basic I.u I.q s) := by
    rw [Labels.Fresh.basic_max pos.u live]
    exact (Nat.cast_le.mpr small.le).trans (le_max_left _ _)
  unfold localBase
  rw [max_eq_left (sub_nonneg.mpr db)]
  have inc := (ordinary_transport left right y).trans transport
  linarith only [fee,inc,site_bill pos v s b flag z live]

#print axioms split_fee
#print axioms ordinary_transport
#print axioms live_budget
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
