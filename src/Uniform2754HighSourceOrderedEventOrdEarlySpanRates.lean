import Uniform2754HighSourceOrderedEventOrdEarlyLookup
import Uniform2754HighSourceOrderedEventOrdEarlySpanPrice
import Uniform2754HighSourceOrderedEventOrdEarlyEndpoints

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {b : ℕ → Bool} {xs : List _root_.Uniform2754.EarlyReplay.Label}
  {ls : List (List Skeleton.Span)} {r : Receipt} (h : Skeleton.partition b xs ls r)
  (i : ↥days) (j : Fin (Skeleton.width i.val.val+1))
variable {path : ℕ → Site} {bit : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {k : ℕ} {d : ℕ → ℚ} {s : Pin → ℝ}
local notation "B" => blocks path bit h

def Rates (path : ℕ → Site) (bit : ℕ → Bool) (k : ℕ) (d : ℕ → ℚ) (s : Pin → ℝ)
    (h : Skeleton.partition b xs ls r) : Prop :=
  ∀ i : ↥days, ∃ (β : ℕ) (raw : Site → ℕ),
    (1 + (d i.val.val : ℝ)) * k ≤ (β : ℝ) ∧
    (∀ y, s (i.val.val,y) * k ≤ (raw y : ℝ)) ∧
    ∀ j, Cap k β raw (rt path bit (i.val.val-1)) (part ls i j) (entry h i j)
      (j.val = Skeleton.width i.val.val)

include hp hb in
theorem daily (hk : 0 < k) (hn : ∀ i, 0 ≤ d i) (hr : ∀ p, 0 ≤ s p)
    (hc : Rates path bit k d s h) (w : (B).Witness) (ha : w.1 ⊆ window path bit) :
    (B).Priced d s w.1 w.2.2 k ((B).code ((B).decodeAll path xs) w) (inputs r) := by
  intro i
  rw [← entries h i]
  apply Scan.fits_of
  intro j
  obtain ⟨β,raw,hd,hw,hcap⟩ := hc i
  obtain ⟨hl,hu⟩ := (mem_filter.mp i.property).2
  obtain ⟨hc',he⟩ := lookup h i j
  simp only [Skeleton.boundaryCheck,Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨hs,hg⟩,hf⟩,hlast⟩ := hc'
  refine ⟨(B).valid_scope path w hs,(B).first_at path w i j hf,(B).last_at path w i j ?_,?_⟩
  · change (if j.val == Skeleton.width i.val.val then _ else _) = true
    by_cases hj : j.val = Skeleton.width i.val.val
    · rw [if_pos (beq_iff_eq.mpr hj)] at hlast ⊢
      exact (Bool.and_eq_true_iff.mp hlast).1
    rw [if_neg (by simpa using hj)] at hlast ⊢
    exact (Bool.and_eq_true_iff.mp hlast).1
  apply price hp hb hl hu hk hn hr hd hw ha hg he (hcap j)
  · intro hj
    rw [Scan.after,dif_neg (by change ¬j.val < Skeleton.width i.val.val; omega)]
  · intro hj
    rw [if_pos (beq_iff_eq.mpr hj)] at hlast
    simpa using (Bool.and_eq_true_iff.mp hlast).2
  · intro hj
    apply (B).flag_at path w
    rw [pos_offset hp hb hl hu]
    rw [if_neg (by simpa using hj)] at hlast
    exact (Bool.and_eq_true_iff.mp hlast).2

#print axioms daily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
