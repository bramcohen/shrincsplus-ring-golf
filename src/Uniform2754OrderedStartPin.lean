import Uniform2754OrderedStartShift
import Alias29PinPrice

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Partial Contacts
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem siteCap (D : ℕ) : siteRate D ≤ base D := by
  rw [siteRate,base,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast ceilingPower (min_le_left D 11) (min_le_right D 11)

variable {X I : Type} {d b : ℕ} {p : X → Contacts.Path} {S : Finset X} {M : ℚ}

def weight (p : X → Contacts.Path) (S : Finset X) (M : ℚ) (b : ℕ) (z : Site) : ℚ :=
  ((S.filter fun x => (p x).site b = z).card : ℚ) / M

theorem weightMass (old : Sparse p blank S d M) (hm : 0 < M) (b : ℕ) :
    ∑ z, weight p S M b z ≤ 1 := by
  unfold weight
  rw [←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
    (f:=fun x => (p x).site b) (fun _ _ => mem_univ _),div_le_iff₀ hm,one_mul]
  exact sparseCount old

theorem weightBound (old : Sparse p blank S d M) (hm : 0 < M)
    (lo : d ≤ b) (hi : b ≤ 44) {y : Site} (start : ∀ x ∈ S, (p x).site d = y)
    (z : Site) : weight p S M b z ≤ base (b-d) := by
  let T := S.filter fun x => (p x).site b = z
  have sub : T ⊆ S := filter_subset _ _
  have h := pin old sub lo hi (fun x hx => start x (sub hx))
    (fun _ hx => (mem_filter.mp hx).2)
  rw [weight,div_le_iff₀ hm,mul_comm]
  exact (sparseCount h).trans (mul_le_mul_of_nonneg_left (siteCap _) hm.le)

/-- Conditional site distributions after the last marked visits. -/
theorem sparseRelative [DecidableEq I] (Q : Finset I) (last : I → ℕ)
    (lo : d ≤ b) (hi : b ≤ 44) (hl : ∀ i ∈ Q, d + last i ≤ b)
    (old : Sparse p blank S d M) (hm : 0 < M)
    {y : Site} (start : ∀ x ∈ S, (p x).site d = y)
    (f : I → X → Contacts.Path) (U : I → Finset X) (N : I → ℚ) (Y δ : I → Site)
    (prior : ∀ i ∈ Q, Sparse (f i) blank (U i) (d+last i) (N i))
    (pos : ∀ i ∈ Q, 0 < N i)
    (marks : ∀ i ∈ Q, ∀ x ∈ U i, (f i x).site (d+last i) = Y i) :
    ∑ z, weight p S M b z * ∏ i ∈ Q, weight (f i) (U i) (N i) b (z + δ i) ≤
      base (b-d) ^ Q.card * factor (fun i => excess (b-d) (last i)) Q := by
  refine shifted Q (b-d) last (fun i hi => by have := hl i hi; omega)
    (weight p S M b) (fun i => weight (f i) (U i) (N i) b)
    (fun i => Equiv.addRight (δ i)) (weightBound old hm lo hi start)
    (weightMass old hm b) ?_ ?_ (fun i h => weightMass (prior i h) (pos i h) b)
  · intro i h z
    exact div_nonneg (by positivity) (pos i h).le
  intro i h z
  rw [Nat.sub_sub]
  exact weightBound (prior i h) (pos i h) (hl i h) hi (marks i h) z

#print axioms sparseRelative
end
end Uniform2754.OrderedStart.Pivot
