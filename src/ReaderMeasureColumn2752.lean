import ReaderMeasureCM2752
import Uniform2752PlayerPathReal

/-! Insert the actual secret after the early draw. ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Finset
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (key key_lo key_hi)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 550

def secret (j : Column) : SecretKey := key j.1 j.2

theorem secret_bijective : Function.Bijective secret := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro i j h
    change key i.1 i.2 = key j.1 j.2 at h
    apply Prod.ext
    · apply Fin.ext
      rw [← key_lo i.1 i.2,h,key_lo]
    · apply Fin.ext
      rw [← key_hi i.1 i.2,h,key_hi]
  · exact columns.trans (Fintype.card_bitVec 256).symm

namespace Space
variable (s : Space) (n : ℕ)

theorem project (test : s.early.I → SecretKey → ℚ) :
    (∑ b : s.Leaf n, s.wt n b * test b.1.1 (secret b.1.2.1)) =
    ∑ a, ∑ j : Column, s.early.wt a / Fintype.card Column * test a (secret j) := by
  rw [s.group n (fun i => test i.1 (secret i.2.1)),Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  simp only [price,← sum_mul,← mul_sum,Draw.total,mul_one]

theorem secret_mass (P : s.early.I → Prop) (sk : SecretKey) :
    (∑ b : s.Leaf n, if P b.1.1 ∧ secret b.1.2.1 = sk then s.wt n b else 0) =
      (∑ a, if P a then s.early.wt a else 0) / Fintype.card SecretKey := by
  obtain ⟨i,rfl⟩ := secret_bijective.surjective sk
  have e := s.project n (fun a k => if P a ∧ k = secret i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at e
  rw [e,sum_div,← Fintype.card_congr (Equiv.ofBijective secret secret_bijective)]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P a
  · simp only [h,true_and,if_true,secret_bijective.injective.eq_iff,sum_ite_eq',
      mem_univ]
  · simp [h]

#print axioms project
#print axioms secret_mass
end Space
#print axioms secret_bijective
end
end Uniform2752.Reader.Prep.Measure
