import Uniform2754OrdinaryHistoryProbeRoll
import Uniform2754OrdinaryHistoryProbeSwitch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Panel
abbrev Slots := Finset (Fin 4)
def frequency {n : ℕ} (f : Fin n → Slots) (s : Slots) := (univ.filter fun h => f h=s).card
theorem group {n : ℕ} (f : Fin n → Slots) (g : Slots → ℚ) :
    (∏ h,g (f h)) = ∏ s,g s ^ frequency f s := by
  rw [←prod_fiberwise_of_maps_to (f:=fun h => g (f h))
    (show ∀ h ∈ univ,f h ∈ (univ : Finset Slots) from fun _ _ => mem_univ _)]
  apply prod_congr rfl
  intro s _
  rw [frequency,←prod_const]
  apply prod_congr rfl
  intro h e
  rw [(mem_filter.mp e).2]

variable {n : ℕ} (k : Fin 3) (a : Roster n) (i : Fin 11)
def slotsAt (h : Fin n) : Slots := univ.filter fun d => eligible k a (slotTime i d) h
def chance (r : Fin (radix i.val)) (s S : Slots) :=
  avg fun z : Fin (radix i.val) => silentAt
    (fun d => d ∈ s ∧ digitAt _ r (slotTime i d) ≤ digitAt _ z (slotTime i d)) S
def grouped (bad x : Mask) (counts : Slots → ℕ) :=
  avg fun r : Fin (radix i.val) => ∑ S ∈ univ.powerset,(signAt bad S * silentAt x S) *
    ∏ s,chance i r s S ^ counts s

theorem groupedRate (j : ℕ) :
    byMasks k j a i = grouped i (fun d => slotTime i d=j)
      (fun d => inherited k j a (slotTime i d)) (frequency (slotsAt k a i)) := by
  unfold byMasks grouped
  apply congrArg avg
  funext r
  rw [maskSeries,signedMask]
  apply sum_congr rfl
  intro S _
  rw [←group (slotsAt k a i) (fun s => chance i r s S)]
  simp only [chance,slotsAt,mem_filter,mem_univ,true_and]
  rfl

#print axioms groupedRate
end Panel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
