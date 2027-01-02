import HeavyPhysicalJoint2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
open LargePort
variable {n : ℕ} {p : Fin 44}
open Reentry.Uniform2754.HighSource.LateCount

def positive (a : Lane) := 0 ≤ a.stay ∧ 0 ≤ a.join ∧ 0 ≤ a.extra

theorem lanes_nn (xs : List Lane) (h : ∀ a ∈ xs, positive a)
    (f : ℕ → ℕ → ℚ) (nn : ∀ i j, 0 ≤ f i j) (c r : ℕ) :
    0 ≤ applyLanes id f xs c r := by
  induction xs generalizing c r with
  | nil => exact nn c r
  | cons i xs ih =>
    obtain ⟨s,j,e⟩ := h i (by simp)
    have t : ∀ a ∈ xs, positive a := fun a ha => h a (by simp [ha])
    exact add_nonneg (add_nonneg (mul_nonneg s (ih t c r)) (mul_nonneg e (ih t c (r+1))))
      (mul_nonneg j (ih t (c+1) r))

theorem grouped_nn {C R O : Lane} (hc : positive C) (hr : positive R) (ho : positive O)
    (n a c : ℕ) : ∀ u ∈ grouped C R O n a c, positive u := by
  intro u h
  simp only [grouped,List.mem_append,List.mem_replicate] at h
  rcases h with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
  · exact hc
  · exact hr
  · exact ho

theorem price_nn (p : Fin 44) (n d : ℕ) (z : Key) : 0 ≤ price p n d z := by
  unfold price
  split
  · unfold price44
    refine mul_nonneg (z.2.coeffNN _ _) (sum_nonneg fun g _ => ?_)
    refine mul_nonneg (by unfold sizeFactor; split <;> norm_num) ?_
    refine lanes_nn _ ?_ _ (Close.endNN p g) _ _
    unfold group44
    apply grouped_nn
    · exact ⟨zero_le_one,by dsimp; positivity,le_rfl⟩
    · norm_num [positive]
    · norm_num [positive]
  split
  · unfold price40
    refine mul_nonneg (z.2.coeffNN _ _) (sum_nonneg fun g _ => ?_)
    refine lanes_nn _ ?_ _ (Fourth.endNN p g) _ _
    unfold group40
    apply grouped_nn
    · refine ⟨sub_nonneg.mpr ?_,by dsimp; positivity,le_rfl⟩
      exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    · norm_num [positive]
    · norm_num [positive]
  · unfold priceTail
    exact mul_nonneg (sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (z.2.coeffNN _ _))) (by unfold leafFactor; positivity)

#print axioms lanes_nn
#print axioms grouped_nn
#print axioms price_nn
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
