import Uniform2754HighSourceOrderedEventOrdPinBucketProduct
import Uniform2754HighSourceOrderedEventOrdPinPackedFactor

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace Bucket
variable {α : Type} [DecidableEq α]
open ForestCert.Packed
set_option exponentiation.threshold 1024
variable {p : Plan α} {f : PinFlow α}

theorem empty_of_zero {U : Finset α} (h : U ∈ group p 0) : U = ∅ := by
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  have h' : p.code x ≤ ∑ i ∈ U, p.code i :=
    single_le_sum (fun i _ => Nat.zero_le (p.code i)) hx
  rw [(mem_filter.mp h).2] at h'
  exact (not_le.mpr (p.pos x)) h'

theorem eval_zero (p : Plan α) (f : PinFlow α) (hf : f.coeff ∅ ≤ 1) :
    eval p f 0 ≤ 1 := by
  by_cases h0 : ∅ ∈ group p 0
  · unfold eval
    rw [sum_eq_single_of_mem ∅ h0]
    · simpa [weight] using hf
    · intro U h hn; exact (hn (empty_of_zero h)).elim
  · have : group p 0 = ∅ := eq_empty_of_forall_notMem fun U hu => h0 (empty_of_zero hu ▸ hu)
    simp [eval,this]

def atom (c : ℝ) (P : Prop) (a : α) : PinFlow α :=
  C c * (1 + if P then X a else 0)

theorem atom_nn {c : ℝ} (hc : 0 ≤ c) (P : Prop) (a : α) : 0 ≤ atom c P a := by
  unfold atom
  exact mul_nonneg (C_nonneg hc) (add_nonneg zero_le_one (by split; exact X_nonneg _; exact le_rfl))

theorem atom_covers {c : ℝ} {P : Prop} {a : α} {e w : ℕ}
    (hc : c * (↑(2^112:ℕ):ℝ) ≤ e) (hc0 : 0 ≤ c)
    (he : e < 2^128) (hw : w < 2^64)
    (hp : P → p.price a * (↑(2^32:ℕ):ℝ) ≤ w) :
    Covers p (atom c P a) (factor e w (p.code a)) (2^144) := by
  intro i _
  rw [factor_field he hw (p.pos a)]
  by_cases hz : i = 0
  · subst i
    rw [if_pos rfl]
    have h : eval p (atom c P a) 0 ≤ c := by
      by_cases h0 : ∅ ∈ group p 0
      · unfold eval
        rw [sum_eq_single_of_mem ∅ h0]
        · simp only [weight,atom,C_mul_coeff,add_coeff,one_coeff]
          by_cases hP : P <;> simp [hP,X,zero_coeff]
        · intro U h hn; exact (hn (empty_of_zero h)).elim
      · have : group p 0 = ∅ := eq_empty_of_forall_notMem fun U hu => h0 (empty_of_zero hu ▸ hu)
        simpa [eval,this] using hc0
    have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (↑(2^144:ℕ):ℝ))
    refine hh.trans ?_
    rw [show (2^144:ℕ) = 2^112 * 2^32 by decide,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [if_neg hz]
  have hne {U : Finset α} (hu : U ∈ group p i) : U ≠ ∅ := by
    rintro rfl
    exact hz (by simpa using (mem_filter.mp hu).2.symm)
  by_cases h : {a} ∈ group p i ∧ P
  · have hi : i = p.code a := by simpa using (mem_filter.mp h.1).2.symm
    unfold eval
    rw [if_pos hi,sum_eq_single_of_mem {a} h.1]
    · simp only [weight,atom,C_mul_coeff,add_coeff,one_coeff,if_pos h.2,X,
        if_true,if_neg (hne h.1),zero_add,mul_one,prod_singleton]
      rw [show (2^144:ℕ) = 2^112 * 2^32 by decide,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm]
      exact mul_le_mul hc (hp h.2) (mul_nonneg (p.nonneg a) (by positivity)) (by positivity)
    · intro U hu hU
      simp [weight,atom,C_mul_coeff,add_coeff,h.2,one_coeff,hne hu,X,hU]
  · have heval : eval p (atom c P a) i = 0 := by
      refine sum_eq_zero fun U hu => ?_
      by_cases hP : P
      · have hU : U ≠ {a} := fun he => h ⟨he ▸ hu,hP⟩
        simp [weight,atom,C_mul_coeff,add_coeff,hP,one_coeff,hne hu,X,hU]
      · simp [weight,atom,C_coeff,hP,hne hu]
    rw [heval,zero_mul]
    exact Nat.cast_nonneg _

#print axioms atom_covers
end Bucket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
