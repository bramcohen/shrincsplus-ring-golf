import Uniform2752InteriorBandPayment
import Uniform2752InteriorBandHeadFinish

/-! RetainedContact2752 §§5–6. The sink deduction does not alter an
ordinary monomial. The first-root order may depend on the monomial.
Keep the residual injection bound on each named set of destinations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts.RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

theorem outside {α : Type} [DecidableEq α] {H : α → ℚ} {v : α} (S : Finset α) (ne : ∀ t ∈ S, t ≠ v) (w : ℚ) :
    (∏ t ∈ S, Function.update H v w t) = ∏ t ∈ S, H t := by
  refine prod_congr rfl fun t ht => ?_
  rw [Function.update_of_ne (ne t ht)]

theorem sweep (L R : Finset ρ)
    (left : ∀ t ∈ L, t < v) (right : ∀ t ∈ R, v < t)
    (b Q a d u : ι → ℚ) (D : Finset ι) (r fee : ℚ)
    (B0 : 0 < M.B) (κ0 : ∀ t m, 0 ≤ M.κ t m)
    (δ0 : ∀ x y, 0 ≤ M.δ x y) (a0 : ∀ x, 0 ≤ M.a x)
    (Y0 : ∀ y ∈ M.Y, M.root y = none)
    (mon : ∀ t, ∀ m ∈ M.Mon t, ∀ x ∈ m, M.root x = some t)
    (dummy : ∀ x ∈ M.sitesOf v, M.a x = 1)
    (sel : ∀ t, t ≠ v → ∀ J ⊆ M.sitesOf t,
      ∑ m ∈ (M.Mon t).filter (fun m => J ⊆ m), M.κ t m * ∏ s ∈ m, P s / M.B ≤
        H t * ∏ x ∈ J, M.a x)
    (unchanged : ∀ x ∉ M.Y, Q x = P x)
    (b0 : ∀ y, 0 ≤ b y) (a1 : ∀ x, 1 ≤ a x)
    (d0 : ∀ y, 0 ≤ d y) (u0 : ∀ y, 0 ≤ u y) (f0 : 0 ≤ fee)
    (budget : ∀ y, b y + (∑ t ∈ L, M.Δ t y) + (d y + u y) + (∑ t ∈ R, M.Δ t y) ≤ Q y)
    (order : ∀ m ∈ M.Mon v, ∃ rank : ι → ℕ, Set.BijOn rank m (range m.card) ∧
      ∀ s ∈ m, b s + (∑ t ∈ L, M.Δ t s) ≤ max (r - rank s) 0)
    (cap : ∀ c, M.ok R c → ∀ m ∈ M.Mon v, ∀ y ∈ M.nonheads R c,
      ∑ x ∈ m ∩ D, M.reduced a y (some x) ≤ d y / M.B)
    (pay : ∀ c, M.ok R c → ∀ W ⊆ M.nonheads R c, ∑ m ∈ M.Mon v,
      M.baseCost v r m * (∏ x ∈ m, a x) * M.residual a (m \ D) W ≤
      fee * ∏ y ∈ W, u y / M.B) :
    M.total (L ∪ insert v R) b ≤ (∏ t ∈ L, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ M.Y, Q y / M.B)) := by
  have nn (t : ρ) (y : ι) : 0 ≤ M.Δ t y :=
    sum_nonneg fun x _ => mul_nonneg (a0 x) (δ0 x y)
  have l0 (y : ι) := add_nonneg (b0 y) (sum_nonneg (s := L) fun t _ => nn t y)
  have du (y : ι) := add_nonneg (d0 y) (u0 y)
  have Q0 (y : ι) : 0 ≤ Q y := le_trans
    (add_nonneg (add_nonneg (l0 y) (du y)) (sum_nonneg fun t _ => nn t y)) (budget y)
  have h := Model.hyp_with_dummy (H := H) B0 κ0 δ0 a0 Y0 mon Q0 dummy (by
    intro t ne J hJ
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (sel t ne J hJ)
    intro m hm
    refine congrArg (M.κ t m * ·) (prod_congr rfl fun s hs => ?_)
    have e := mon t m (mem_filter.mp hm).1 s hs
    rw [unchanged s (fun hy => by have := Y0 s hy; simp [e] at this)])
  have out := Model.staged h L R left right b (fun y => d y + u y) fee b0 du f0 budget (by
    intro c hc K hK
    refine le_trans (sum_le_sum ?_) (Model.first_payment (I := R) (K := K) h c r a1 d0
      (fun m hm y hy => cap c hc m hm y (hK hy)) (fun W hw => pay c hc W (hw.trans hK)))
    intro cv hcv
    have hm := (mem_filter.mp (mem_filter.mp hcv).1).2.1.1
    obtain ⟨rank,bij,le⟩ := order cv.1 hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Model.falling_bound cv.1 B0 bij l0 le) (κ0 _ _))
      (prod_nonneg fun y _ => Model.edge_nonneg h _ y))
  rwa [@outside ρ LinearOrder.toDecidableEq H v L (fun t ht => (left t ht).ne),@outside ρ LinearOrder.toDecidableEq H v R (fun t ht => (right t ht).ne')] at out

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
