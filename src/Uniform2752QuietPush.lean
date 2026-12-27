import Uniform2752QuietLift

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): a product fill average as an expectation over independent typed outcomes.
Statement first. `mix_push_sum`: for a finite outcome type `Ω` with `ι : Ω → Site`, weights `W h : Ω → ℚ`, and measures
`μ h s = ∑ x, if ι x = s then W h x else 0`, the sum over site vectors of `(∏ h, μ h (e h)) * F e` equals the sum over outcome vectors
`x : H → Ω` of `(∏ h, W h (x h)) * F (fun h => ι (x h))`.
`pushι c`, `pushW a p`: the outcome type `Fin 3 × shifts` (type 0 = centered, type 1 = a side offset `d ∈ shifts`, type 2 = neutral, at the
site `c + 1`), with weights `a / 6`, `p`, `(1 - a - 6 p) / 6`. `fill_push`: for every `G`,
`∑ x, pushW a p x * G (pushι c x) = ∑ s, fill c a p s * G s`, and `fill_point`: `fill c a p s = ∑ x, if pushι c x = s then pushW a p x else 0`.
So a fill measure is the image of independent typed outcomes, a centered slot having `a = 1`, `p = 0`.
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H Ω : Type} [Fintype H] [DecidableEq H] [Fintype Ω]

theorem mix_push_sum (ι : Ω → Site) (W : H → Ω → ℚ) (μ : H → Site → ℚ)
    (hμ : ∀ h s, μ h s = ∑ x, if ι x = s then W h x else 0) (F : (H → Site) → ℚ) :
    ∑ e : H → Site, (∏ h, μ h (e h)) * F e =
      ∑ x : H → Ω, (∏ h, W h (x h)) * F (fun h => ι (x h)) := by
  have hprod : ∀ e : H → Site, ∏ h, μ h (e h) =
      ∑ x : H → Ω, if (fun h => ι (x h)) = e then ∏ h, W h (x h) else 0 := by
    intro e
    rw [prod_congr rfl (fun h _ => hμ h (e h))]
    rw [Finset.prod_univ_sum (fun _ : H => (univ : Finset Ω))
      (fun h x => if ι x = e h then W h x else 0), Fintype.piFinset_univ]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.prod_ite_zero]
    simp only [mem_univ, forall_true_left, funext_iff]
  simp_rw [hprod, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul, sum_ite_eq]

def pushι (c : Site) (x : Fin 3 × shifts) : Site :=
  if x.1 = 0 then c else if x.1 = 1 then c + x.2.1 else c + 1

def pushW (a p : ℚ) (x : Fin 3 × shifts) : ℚ :=
  if x.1 = 0 then a / 6 else if x.1 = 1 then p else (1 - a - 6 * p) / 6

theorem fill_push (c : Site) (a p : ℚ) (G : Site → ℚ) :
    ∑ x : Fin 3 × shifts, pushW a p x * G (pushι c x) = ∑ s, fill c a p s * G s := by
  rw [fill_dot, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hsh : (shifts : Finset Site).card = 6 := by decide
  have hcard : Fintype.card (shifts : Finset Site) = 6 := by rw [Fintype.card_coe]; exact hsh
  have hreg : ∑ v ∈ regions c, G v = ∑ d : shifts, G (c + d.1) := by
    rw [regions, sum_image (fun x _ y _ h => add_left_cancel h)]
    exact (sum_coe_sort shifts (fun d => G (c + d))).symm
  have e0 : ∀ d : shifts, pushW a p (0, d) * G (pushι c (0, d)) = a / 6 * G c := fun d => by
    simp [pushW, pushι]
  have e1 : ∀ d : shifts, pushW a p (1, d) * G (pushι c (1, d)) = p * G (c + d.1) := fun d => by
    simp [pushW, pushι]
  have e2 : ∀ d : shifts, pushW a p (2, d) * G (pushι c (2, d)) =
      (1 - a - 6 * p) / 6 * G (c + 1) := fun d => by
    simp [pushW, pushι]
  rw [sum_congr rfl (fun d _ => e0 d), sum_congr rfl (fun d _ => e1 d),
    sum_congr rfl (fun d _ => e2 d), sum_const, sum_const, card_univ, hcard, hreg, ← mul_sum]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem fill_point (c : Site) (a p : ℚ) (s : Site) :
    fill c a p s = ∑ x : Fin 3 × shifts, if pushι c x = s then pushW a p x else 0 := by
  have h := fill_push c a p (fun s' => if s' = s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  rw [← h]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : pushι c x = s <;> simp [hx]

#print axioms mix_push_sum
#print axioms fill_push
#print axioms fill_point
end
end Short2755.Primary.RootGame.Alias29.Reentry
