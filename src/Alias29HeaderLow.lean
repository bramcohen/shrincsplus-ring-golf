import Alias29HeaderTracks
open Finset
namespace Alias29.Header
set_option maxHeartbeats 1000000
attribute [local irreducible] alive lost hit
private theorem small (B : ℕ) (L H : ℕ → ℕ)
    (h0 : B + L 0 = 32)
    (h1 : ∀ i ≤ 6, L i ≤ 2*H i)
    (h2 : (∑ i ∈ range 6, H i) ≤ 15)
    (h3 : H 6 ≤ 15)
    (h4 : ∀ i ≥ 7, L i ≤ 2^(i-6)*15)
    (h5 : weight 15 0*B ≤ ∑ i ∈ range 11, weight 15 (i+1)*L (i+1)) : False := by
  have e0 := h1 0 (by decide)
  have e1 := h1 1 (by decide)
  have e2 := h1 2 (by decide)
  have e3 := h1 3 (by decide)
  have e4 := h1 4 (by decide)
  have e5 := h1 5 (by decide)
  have e6 := h1 6 (by decide)
  have e7 := h4 7 (by decide)
  have e8 := h4 8 (by decide)
  have e9 := h4 9 (by decide)
  have e10 := h4 10 (by decide)
  have e11 := h4 11 (by decide)
  simp only [sum_range_succ, sum_range_zero] at h2 h5
  change 869019006976*B ≤ 0 + 434509503488*L 1 + 218991631264*L 2 + 110371196192*L 3 + 55626785776*L 4 + 28035748928*L 5 + 14129940334*L 6 + 7121450402*L 7 + 3589190656*L 8 + 1808941568*L 9 + 911701504*L 10 + 459494912*L 11 at h5
  omega

theorem impossible {q U : ℕ} (s : Stream q) (t : Tracks s) (hr : Rooted s U)
    (hu : U ≤ 64) (hq : q ≤ 15) : False := by
  apply small (alive s 5).card (fun i => (lost s (4+i)).card) (fun i => (hit t (4+i)).card)
  · have eq : alive s 4 = range 16 := by
      ext i
      rw [filled s hr hu (by decide),mem_range]
      rfl
    have e := split_level s 4
    rw [eq,card_range] at e
    exact e
  · intro i hi
    exact bound_lost t (4+i) (by omega)
  · exact (pack t 4 6 (by decide)).trans hq
  · exact (card_le_univ _).trans ((Fintype.card_fin _).le.trans hq)
  · intro i hi
    have h := late_bound s (j:=4+i) (by omega)
    rw [show 4+i-10=i-6 by omega] at h
    exact h.trans (Nat.mul_le_mul_left _ hq)
  · have h := necessary (dual ⟨15,by decide⟩) s hq
    refine h.trans (sum_le_sum ?_)
    intro i _
    rw [show 4+(i+1)=5+i by omega]
    exact le_rfl
end Alias29.Header

-- rss41003
