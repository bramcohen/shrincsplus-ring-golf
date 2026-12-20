import Uniform2754HighSourceOrderedEventOrdNegativeParents
import Uniform2754HighSourceOrderedEventOrdNegativeLaw
import Uniform2754HighSourceOrderedEventWideZero

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) {t : ℕ}

def Charges (t : ℕ) (f : ℚ) : Prop :=
  probability (fun y => H y ∧ resolves k x y t) ≤ probability H * (2*f) ∧
  probability (fun y => H y ∧ onS k x y (t+1)) ≤ probability H * f

theorem off_rates (hoff : ∀ y, H y → ¬onS k x y t)
    (law : SiteLaw k H t (2/2048)) (hx : Exposed k t H) (ht : t < 46) :
    Charges k x H t (1/2048) := by
  let test := fun (S : Finset Site) (y : Ticket) => H y ∧ (Event.path k y).site t ∈ S
  have hh : ∀ S : Finset Site, S.card ≤ 1 →
      probability (test S) ≤ probability H * (2/2048) := by
    intro S hs
    apply (law S).trans
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    have : (S.card : ℚ) ≤ 1 := by exact_mod_cast hs
    linarith
  constructor
  · apply le_trans _ ((hh _ (resolving_card k x t)).trans (by exact le_of_eq (by ring)))
    apply probMono
    exact fun y h => ⟨h.1,mem_erase.mpr ⟨hoff y h.1,resolves_site_mem k x y t h.2⟩⟩
  have he : Exposed k t (test (arriving k x t)) := by
    apply hx.both
    intro a ha n y b hy
    rw [Wide.start k y a b ha ht.le]
    exact hy
  apply le_trans _ ((turnExact he ht (!(Event.turn x t))).le.trans _)
  · apply probMono
    exact fun y h => ⟨⟨h.1,mem_erase.mpr ⟨hoff y h.1,arrive_site_mem k x y t h.2⟩⟩,
      arrival_bit k x y t (hoff y h.1) h.2⟩
  linarith [hh _ (arriving_card k x t)]

theorem small_rates (hoff : ∀ y, H y → ¬onS k x y t)
    (hw : Event.width k * 2^t ≤ 1024) : Charges k x H t 0 := by
  have hz : ∀ P : Ticket → Prop, (∀ y, H y → ¬P y) →
      probability (fun y => H y ∧ P y) = 0 := by
    intro P h
    have e : (fun y => H y ∧ P y) = fun _ => False :=
      funext fun y => propext (iff_false_intro (fun a => h y a.1 a.2))
    rw [e]
    simp [probability,Contacts.Masks.ind,avg]
  unfold Charges
  rw [hz _ (fun y h => wide_zero_res k x t hw y (hoff y h)),
    hz _ (fun y h => wide_zero_arr k x t hw y (hoff y h))]
  simp

#print axioms off_rates
#print axioms small_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
