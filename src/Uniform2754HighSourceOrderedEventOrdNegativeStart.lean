import Uniform2754HighSourceOrderedEventOrdNegativeScreen
import Uniform2754HighSourceOrderedEventOrdNegativeFresh
import Uniform2754HighSourceOrderedEventOrdNegativeRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop)

def wideDates (t : ℕ) := (range t).filter fun d => 1024 < Event.width k * 2^d

def pending (t : ℕ) := noAlias k x H (fun y => onS k x y 0) (wideDates k t)

theorem pending_off {t : ℕ} (y : Ticket) (h : pending k x H t y) : ¬onS k x y t := by
  suffices ∀ d ≤ t, ¬onS k x y d from this t le_rfl
  intro d
  induction d with
  | zero => exact fun _ => h.2.1
  | succ d ih =>
    intro hd
    have ho := ih (by omega)
    by_cases hw : Event.width k * 2^d ≤ 1024
    · exact wide_zero_arr k x d hw y ho
    intro ha
    exact h.2.2 d (mem_filter.mpr ⟨mem_range.mpr hd,lt_of_not_ge hw⟩)
      (mem_union_right _ (mem_erase.mpr ⟨ho,arrive_site_mem k x y d ha⟩))

theorem fresh_rates (hr : ranksOnly H) {t : ℕ} (ht : t < 46)
    (K : Ticket → Prop) (lo : ∀ y, pending k x H t y → K y) (hi : ∀ y, K y → H y)
    (hx : Exposed k t K) (ho : ∀ y, K y → ¬onS k x y t) :
    Charges k x K t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  split
  next hw => exact small_rates k x K ho hw
  next hw =>
    have hd : ∀ d ∈ wideDates k t, d < t :=
      fun _ h => mem_range.mp (mem_filter.mp h).1
    apply off_rates k x K ho _ hx ht
    apply retained_law k x H (fun y => onS k x y 0) _ K lo hi hd ht.le
    · exact owner_cost k hr ((Event.path k x).site 0)
    · exact fun d h => fresh_flat k hr ((hd d h).le.trans ht.le) (mem_filter.mp h).2
    exact fresh_flat k hr ht.le (lt_of_not_ge hw)

theorem pending_rates (hr : ranksOnly H) {t : ℕ} (ht : t < 46) :
    Charges k x (pending k x H t) t (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  apply fresh_rates k x H hr ht _ (fun _ h => h) (fun _ h => h.1) _ (pending_off k x H)
  have hd : ∀ d ∈ wideDates k t, d < t :=
    fun _ h => mem_range.mp (mem_filter.mp h).1
  apply noAlias_exposed k x H _ _ _ _ hd ht.le
  · intro a _ n y b hy
    exact (hr _ _ (Wide.ranks y a b)).mpr hy
  intro a _ n y b hy
  unfold onS
  rw [Wide.start k y a b (Nat.zero_le a) (by decide : 0 ≤ 46)]
  exact hy

#print axioms pending_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
