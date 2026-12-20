import Uniform2754HighSourceOrderedEventOrdNegativeScreen
import Uniform2754HighSourceOrderedEventOrdNegativeRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (s : ℕ)

/-- The first possible contact after a departure has only ten fresh turns.
Charge its two excluded parents separately in the initial allowance. -/
def firstTest (y : Ticket) := (Event.path k y).site (s+10) ∈ aliases k x (s+10)

def released (t : ℕ) :=
  noAlias k x H (firstTest k x s) (Ico (s+11) t)

theorem ten_law (hx : Exposed k s H) (ht : s+10 ≤ 46) :
    SiteLaw k H (s+10) (2/2048) := by
  intro S
  apply (aliasAfter hx (by omega : s ≤ s+10) ht S).trans
  rw [show s+10-s = 10 by omega,rateAfter_small (by decide)]
  norm_num

theorem first_cost (hx : Exposed k s H) (ht : s+10 ≤ 46) :
    probability (fun y => H y ∧ firstTest k x s y) ≤ probability H * (1/16) := by
  apply (ten_law k H s hx ht (aliases k x (s+10))).trans
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  have : ((aliases k x (s+10)).card : ℚ) ≤ 2 := by exact_mod_cast aliases_card k x (s+10)
  linarith

theorem released_off (ho : ∀ y, H y → ¬onS k x y (s+10))
    {t : ℕ} (hu : s+11 ≤ t) (y : Ticket) (h : released k x H s t y) :
    ¬onS k x y t := by
  suffices ∀ d, s+10 ≤ d → d ≤ t → ¬onS k x y d from this t (by omega) le_rfl
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact fun _ => ho y h.1
  | succ d hd ih =>
    intro hdt ha
    have hm : (Event.path k y).site d ∈ aliases k x d :=
      mem_union_right _ (mem_erase.mpr ⟨ih (by omega),arrive_site_mem k x y d ha⟩)
    by_cases e : d = s+10
    · subst d
      exact h.2.1 hm
    exact h.2.2 d (mem_Ico.mpr ⟨by omega,by omega⟩) hm

theorem retained_rates (hx : Exposed k s H) {t : ℕ} (hu : s+11 ≤ t) (ht : t < 46)
    (K : Ticket → Prop) (lo : ∀ y, released k x H s t y → K y) (hi : ∀ y, K y → H y)
    (he : Exposed k t K) (ho : ∀ y, K y → ¬onS k x y t) :
    Charges k x K t (1/2048) := by
  have hd : ∀ d ∈ Ico (s+11) t, d < t := fun _ h => (mem_Ico.mp h).2
  apply off_rates k x K ho _ he ht
  apply retained_law k x H (firstTest k x s) _ K lo hi hd ht.le (first_cost k x H s hx (by omega))
  · exact fun d h => released_law k H hx (mem_Ico.mp h).1 ((hd d h).le.trans ht.le)
  exact released_law k H hx hu ht.le

theorem released_rates (hx : Exposed k s H) (ho : ∀ y, H y → ¬onS k x y (s+10))
    {t : ℕ} (hu : s+11 ≤ t) (ht : t < 46) :
    Charges k x (released k x H s t) t (1/2048) := by
  have hd : ∀ d ∈ Ico (s+11) t, d < t := fun _ h => (mem_Ico.mp h).2
  apply retained_rates k x H s hx hu ht _ (fun _ h => h) (fun _ h => h.1) _
    (released_off k x H s ho hu)
  apply noAlias_exposed k x H _ _ (hx.later (by omega)) _ hd ht.le
  intro a ha n y b hy
  unfold firstTest
  rw [Wide.start k y a b (by omega : s+10 ≤ a) (by omega : s+10 ≤ 46)]
  exact hy

#print axioms released_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
