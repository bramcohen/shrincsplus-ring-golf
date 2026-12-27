import Uniform2752QuietPush

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the product fill average grouped by the type of every slot.
Statement first. `typeW a p i` is the type weight (`a` for type 0, centered; `6 p` for type 1, a side offset; `1 - a - 6 p` for type 2,
neutral at `c + 1`). `avgOff c τ F` is the average of `F` over the independent uniform offsets `o : H → shifts`
(`(∑ o, F (fun h => pushι c (τ h, o h))) / 6 ^ card H`).
`type_expand`: `∑ e, (∏ h, fill c (a h) (p h) (e h)) * F e = ∑ τ : H → Fin 3, (∏ h, typeW (a h) (p h) (τ h)) * avgOff c τ F`.
`typeW_sum`: `∑ i : Fin 3, typeW a p i = 1`.
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

def typeW (a p : ℚ) (i : Fin 3) : ℚ := if i = 0 then a else if i = 1 then 6 * p else 1 - a - 6 * p

theorem typeW_sum (a p : ℚ) : ∑ i : Fin 3, typeW a p i = 1 := by
  simp [Fin.sum_univ_three, typeW]

def avgOff (c : Site) (τ : H → Fin 3) (F : (H → Site) → ℚ) : ℚ :=
  (∑ o : H → shifts, F (fun h => pushι c (τ h, o h))) / 6 ^ Fintype.card H

theorem pushW_eq (a p : ℚ) (x : Fin 3 × shifts) : pushW a p x = typeW a p x.1 / 6 := by
  obtain ⟨i, d⟩ := x
  fin_cases i <;> simp [pushW, typeW] <;> ring

theorem type_expand (c : Site) (a p : H → ℚ) (F : (H → Site) → ℚ) :
    ∑ e : H → Site, (∏ h, fill c (a h) (p h) (e h)) * F e =
      ∑ τ : H → Fin 3, (∏ h, typeW (a h) (p h) (τ h)) * avgOff c τ F := by
  rw [mix_push_sum (pushι c) (fun h => pushW (a h) (p h)) (fun h => fill c (a h) (p h))
    (fun h s => fill_point c (a h) (p h) s) F]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (fun _ : H => Fin 3) (fun _ : H => shifts)).symm
    (fun x : H → Fin 3 × shifts => (∏ h, pushW (a h) (p h) (x h)) * F (fun h => pushι c (x h)))]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun τ _ => ?_
  unfold avgOff
  rw [mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun o _ => ?_
  have hp : ∏ h, pushW (a h) (p h) ((Equiv.arrowProdEquivProdArrow (fun _ : H => Fin 3)
      (fun _ : H => shifts)).symm (τ, o) h) = (∏ h, typeW (a h) (p h) (τ h)) / 6 ^ Fintype.card H := by
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply, pushW_eq, prod_div_distrib, prod_const,
      card_univ]
  rw [hp]
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply]
  ring

#print axioms type_expand
#print axioms typeW_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry
