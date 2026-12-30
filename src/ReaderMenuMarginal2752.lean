import ReaderMenuChoice2752
import ReaderMenuGrid2752

/-! PhysicalMenu2752.md, Using a single grid marginal. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu Uniform2754.Menu.Transport Uniform2754.Menu.Transport.Probe
open Uniform2754.Compiler.Tape.ReaderService.Account
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 550
set_option maxHeartbeats 1200000

theorem request_eM {Ω A S C : Type} [Fintype Ω] [Fintype A] [Fintype S] [Fintype C]
    {sz : Sizes} (M Z : Ω → A → S → ℚ)
    (D : C → Type) [∀ c, Fintype (D c)] [∀ c, DecidableEq (D c)]
    (E : ∀ c, D c → Finset Label)
    (req : ∀ c, (D c → Label) → Request sz (D c))
    (scale : C → ℚ) (nonneg : ∀ c, 0 ≤ scale c)
    (small : ∀ c j, (E c j).card ≤ 24)
    (dst : ∀ c, (D c → Label) → Ω × A × S)
    (law : ∀ f : Ω → A → S → ℚ, (∑ ω, ∑ a, ∑ s, f ω a s) =
      ∑ c, scale c * ∑ x ∈ box (E c), weight (E c) x *
        f (dst c x).1 (dst c x).2.1 (dst c x).2.2)
    (stable : ∀ c, StableAt (E c) (fun x => (req c x).probe))
    (val : ∀ c, ∀ x ∈ box (E c), ∀ j, (req c x).M.val j = encode (x j))
    (event : ∀ c, ∀ x ∈ box (E c), let u := req c x
      M (dst c x).1 (dst c x).2.1 (dst c x).2.2 ≤
        if u.active ∧ u.M.Hit u.hid u.es u.ring then 1 else 0)
    (count : ∀ c, ∀ x ∈ box (E c),
      (if (req c x).active then (1 : ℚ) else 0) ≤
        Z (dst c x).1 (dst c x).2.1 (dst c x).2.2) :
    (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s := by
  apply partial_eM M Z D E (fun c x => (req c x).probe) scale nonneg small stable
  · rw [law M]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (nonneg c)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (event c x hx) (positive _ (small c) x))
    by_cases h : (req c x).active ∧
        (req c x).M.Hit (req c x).hid (req c x).es (req c x).ring
    · have hw : wins (fun y => (req c y).probe) x :=
        (req c x).hit x h.1 (val c x hx) h.2
      rw [if_pos h,if_pos hw,mul_one]
    · rw [if_neg h,mul_zero]
      split
      · exact positive _ (small c) x
      · exact le_rfl
  · rw [law Z]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (nonneg c)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x hx => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (count c x hx) (positive _ (small c) x))
    by_cases h : (req c x).probe ≠ none
    · obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp h
      rw [if_pos h,if_pos (((req c x).probe_iff p).mp hp).1,mul_one]
    · rw [if_neg h]
      split
      · rw [mul_one]
        exact positive _ (small c) x
      · simp only [mul_zero, le_refl]

#print axioms request_eM
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
