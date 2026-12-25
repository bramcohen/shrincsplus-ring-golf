import Alias29PortNum
import Uniform2752CapCheck

/-! Copied unchanged in content from the private tree (`Uniform2753CapSound`, adapted from
`Alias29PortNum.check_sound`); layout-free.  `modulus_sound` is in the namespace
`ShrincsGolfCandidate.Match.Num.Cap2752`. -/
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
namespace Num
namespace Cap2752
set_option autoImplicit false

lemma upper_sound (m x : ℕ) (X : ℝ) (h0 : 0 ≤ X) (hx : X * S ≤ x) :
    X ^ m * S ≤ upper m x := by
  unfold upper
  induction m with
  | zero => simp [raiseBy]
  | succ n ih =>
    rw [raiseBy]
    refine le_trans ?_ (le_div_succ _ _ (by unfold S; positivity))
    rw [le_div_iff₀ S_pos]
    push_cast
    calc
      X ^ (n+1) * S * S = (X ^ n * S) * (X * S) := by ring
      _ ≤ _ := mul_le_mul ih hx (mul_nonneg h0 S_pos.le) (Nat.cast_nonneg _)

theorem modulus_sound (b n T mn zn f e : ℕ) (hb : 0 < b) (h : byModulus b n T mn zn f e = true) :
    pT (Fin (b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [byModulus, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, hL⟩, hz⟩, hzD⟩, hf⟩ := h
  have hS := S_pos
  have hD := D_pos
  set L := exL (b * mn) n 0 S
  set P := upper b (phiU mn zn f f 0 S (S * mn / D + 1))
  have hz' : (0 : ℝ) < zn := by exact_mod_cast hz
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set p := pT (Fin (b)) n n (T + 1)
  have hp : 0 ≤ p := pr_nonneg _
  have hf' : 2 * ((mn : ℝ) / D) ≤ f + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hD]; exact_mod_cast hf
  have : Nonempty (Fin (b)) := ⟨⟨0, by positivity⟩⟩
  have main := pT_le (R := Fin (b)) ((zn : ℝ) / D) ((mn : ℝ) / D) (by positivity)
    (by rw [div_le_one hD]; exact_mod_cast hzD) (by positivity) n n T
  rw [Fintype.card_fin] at main
  have a1 : phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n * S ≤ phiU mn zn f f 0 S (S * mn / D + 1) := by
    have := phiU_sound mn zn f n (n + 1) hzD hf' f 0 S (S * mn / D + 1) (by simp) (by
      refine le_trans (le_of_eq ?_) (le_div_succ _ _ (by unfold D; positivity))
      push_cast; ring) (by simpa using hf')
    rwa [← range_eq_Ico] at this
  have phi0 : 0 ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (ex_nonneg _ (by positivity))
  have a2 := upper_sound b _ _ phi0 a1
  have a3 : (L : ℝ) ≤ ex n (((b : ℕ) : ℝ) * ((mn : ℝ) / D)) * S := by
    have := exL_sound (b * mn) n 0 S (by simp)
    rw [← range_eq_Ico, zero_add] at this
    convert this using 2
    unfold ex
    refine sum_congr rfl fun i _ => ?_
    congr 2
    push_cast; ring
  set E := ex n (((b : ℕ) : ℝ) * ((mn : ℝ) / D))
  have hE : 0 ≤ E := ex_nonneg _ (by positivity)
  have h1' : (P : ℝ) * S * D ^ T * 2 ^ (e + 10) ≤ 1023 * zn ^ T * (L * L) := by exact_mod_cast h1
  have key : p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L)) ≤ 1023 * ((zn : ℝ) ^ T * (L * L)) := by
    calc p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * (L * L))
        ≤ p * 2 ^ (e + 10) * ((zn : ℝ) ^ T * ((E * S) * (E * S))) := by gcongr
      _ = (p * ((zn : ℝ) / D) ^ T * (E * E)) * (S * S * D ^ T * 2 ^ (e + 10)) := by
          rw [div_pow]; field_simp
      _ ≤ phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ b * (S * S * D ^ T * 2 ^ (e + 10)) := by
          exact mul_le_mul_of_nonneg_right main (by positivity)
      _ = (phi ((zn : ℝ) / D) ((mn : ℝ) / D) n n ^ b * S) * (S * D ^ T * 2 ^ (e + 10)) := by ring
      _ ≤ P * (S * D ^ T * 2 ^ (e + 10)) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = P * S * D ^ T * 2 ^ (e + 10) := by ring
      _ ≤ 1023 * zn ^ T * (L * L) := h1'
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right key (by positivity)

end Cap2752
end Num
end ShrincsGolfCandidate.Match
