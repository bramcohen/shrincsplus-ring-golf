import Uniform2752LargeFirstReadOrdinaryKeys

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board
variable {H N Y : Type} {h : ℕ} {t : Timeline} {c : Change} {B : Finset (ℕ × ℕ)}
  [DecidableEq H] [DecidableEq N]
local notation "X" => Board t c H (Keys B) N h

/-- Estimate the ordinary menu on physical keys before embedding those
keys into the full set of visits. Zero fees require no price bound. -/
theorem ordinary_menu (D : Finset Y) (A : Y → Finset (ℕ × ℕ)) (fee : Y → ℚ)
    (p α : X → ℚ) (P a : ℕ × ℕ → ℚ) (v : ℚ)
    (sub : ∀ y ∈ D, A y ⊆ B) (hf : ∀ y ∈ D, 0 ≤ fee y)
    (hp : ∀ z, 0 ≤ p z) (ha : ∀ z, 0 ≤ α z) (hv : 0 ≤ v)
    (bound : ∀ y ∈ D, fee y ≠ 0 → ∀ i : Keys B, i.val ∈ A y → p (paid i) ≤ P i.val)
    (eq : ∀ i : Keys B, α (paid i) = a i.val)
    (ord : ∀ R, (∑ y ∈ D, if R ⊆ A y then fee y * ∏ u ∈ A y, P u else 0) ≤
      v * ∏ u ∈ R, a u) (J : Finset X) :
    (∑ y ∈ D, if J ⊆ ordinary B (A y) then fee y * Donor.plain p (ordinary B (A y))
        else 0) ≤ v * ∏ z ∈ J, α z := by
  have nn (y : Y) (hy : y ∈ D) : 0 ≤ fee y * ∏ u ∈ A y, P u := by
    by_cases h : fee y = 0
    · simp [h]
    refine mul_nonneg (hf y hy) (prod_nonneg fun u hu => ?_)
    exact (hp _).trans (bound y hy h ⟨u,sub y hy hu⟩ hu)
  by_cases hit : ∃ y ∈ D, J ⊆ ordinary B (A y)
  · obtain ⟨y,_,hy⟩ := hit
    have same : (∏ u ∈ J.image keyOf, a u) = ∏ z ∈ J, α z := by
      rw [prod_image (keys_of_ordinary hy).2]
      refine prod_congr rfl fun z hz => ?_
      obtain ⟨i,_,rfl⟩ := paid_of_mem (hy hz)
      exact (eq i).symm
    rw [← same]
    refine le_trans ?_ (ord _)
    refine sum_le_sum fun m hm => ?_
    split
    next h =>
      rw [if_pos (keys_of_ordinary h).1]
      by_cases zero : fee m = 0
      · simp [zero]
      exact mul_le_mul_of_nonneg_left (ordinary_prod (sub m hm) p P hp
        (bound m hm zero)) (hf m hm)
    split
    · exact nn m hm
    exact le_rfl
  rw [sum_eq_zero (fun y hy => if_neg (fun h => hit ⟨y,hy,h⟩))]
  exact mul_nonneg hv (prod_nonneg fun _ _ => ha _)

#print axioms ordinary_menu
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
