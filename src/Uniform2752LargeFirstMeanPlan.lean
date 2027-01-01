import Uniform2752LargeFirstTargetColumn

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts PhysicalRanks Paths Batch Donor
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def meanQuote (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  min (plainQuote k A f G) (avg fun c => guardQuote k (changeColumn k r c) A f G)

theorem mean_le (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) :
    avg (fun c => cappedQuote k (changeColumn k r c) A f G) ≤ meanQuote k r A f G := by
  refine le_min ?_ (avg_order fun c => min_le_right _ _)
  refine le_trans ?_ (fixed_column (X := Column) (plainQuote k A f G)).le
  exact avg_order fun c => min_le_left _ _

def meanPlan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  let D := ordinaryDates j M
  let w := Event.path k r
  ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
    pickCost D K T m * meanQuote k r (footprint w D m) f
      (fun v => frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v))

theorem target_plan (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) :
    avg (fun c => planQuote P k j b t (changeColumn k r c) M S K T) ≤
      meanPlan P k j b t r M S K T := by
  let D := ordinaryDates j M
  let w := Event.path k r
  let G := fun v : Fin q → Tape45 (Event.width k) =>
    frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)
  refine avg_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
    (pickCost D K T) (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) _
    (fun m f c => cappedQuote k (changeColumn k r c) (footprint w D m) f G)
    (fun m f => meanQuote k r (footprint w D m) f G) ?_
    (fun _ _ _ _ => mean_le _ _ _ _ _)
  intro c
  have h := same_target k r c
  have bounds : ∀ s ∈ D, s < 44 := fun _ hs => mem_range.mp (mem_filter.mp hs).1
  unfold planQuote
  dsimp only
  rw [h.plans_eq]
  refine sum_congr rfl fun m _ => ?_
  rw [h.footprint_eq bounds m]
  have same : (fun v : Fin q → Tape45 (Event.width k) =>
      frontWeight P k j b t (changeColumn k r c) M S (fun l => (v l).1) (bundle45 k v)) = G :=
    funext fun v => target_weight P k j b t r c M S _ _ hj
  rw [same]

end Refresh
namespace Tariff
open Contacts Paths Batch Refresh
open Uniform2752InteriorBandTariff

def meanBill {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  avg fun r => (∑ M, meanPlan P k j b t r M S K T) * ((Event.width k ^ q : ℕ) : ℚ)

theorem avg_mul_sum {Y I : Type} [Fintype Y] [Fintype I]
    (F : Y → I → ℚ) (G : I → ℚ) (x : ℚ) (hx : 0 ≤ x)
    (pay : ∀ i, avg (fun y => F y i) ≤ G i) :
    avg (fun y => (∑ i, F y i) * x) ≤ (∑ i, G i) * x := by
  have h := mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) fun i _ => pay i) hx
  rw [← avg_label F] at h
  unfold avg at h ⊢
  rw [← sum_mul,← div_mul_eq_mul_div]
  exact h

theorem plan_le_mean {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (hj : j < 36) :
    planBill P k j b t S K T ≤ meanBill P k j b t S K T := by
  unfold planBill meanBill
  rw [target_average k]
  apply avg_order
  intro r
  exact avg_mul_sum (fun c M => planQuote P k j b t (changeColumn k r c) M S K T)
    (fun M => meanPlan P k j b t r M S K T) _ (by positivity)
    (fun M => target_plan P k j b t r M S K T hj)

end Tariff
#print axioms Refresh.mean_le
#print axioms Refresh.target_plan
#print axioms Tariff.plan_le_mean
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
