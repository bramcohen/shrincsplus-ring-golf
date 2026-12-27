import Uniform2752QuietStep

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): lifting the rates of the independent fill trials, slot by slot, against a flat test function.
Statement first. `fill_dot`: `∑ s, fill x a p s * G s = a * G x + p * ∑ v ∈ regions x, G v + (1 - a - 6 p) * G (x + 1)`.
`fill_lift`: if `G (x+1) ≤ G x` and `G (x+1) ≤ G v` on the six regions, and `a ≤ a'`, `p ≤ p'`, then
`∑ s, fill x a p s * G s ≤ ∑ s, fill x a' p' s * G s` (moving mass from the neutral site to the center and the regions never decreases the average).
`prod_mono`: for weights `μ1 μ2 : H → Site → ℚ ≥ 0` such that for every slot `h` and every vector `e0`
`∑ s, μ1 h s * F (update e0 h s) ≤ ∑ s, μ2 h s * F (update e0 h s)`, the product measures compare:
`∑ e, (∏ h, μ1 h (e h)) * F e ≤ ∑ e, (∏ h, μ2 h (e h)) * F e`. It is `quiet_slot_step` applied one slot at a time.
The hypotheses are jointly satisfiable (for example `μ1 = μ2`). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem fill_dot (x : Site) (a p : ℚ) (G : Site → ℚ) :
    ∑ s, fill x a p s * G s =
      a * G x + p * ∑ v ∈ regions x, G v + (1 - a - 6 * p) * G (x + 1) := by
  have h1 : ∑ s : Site, (if s = x then a else 0) * G s = a * G x := by
    simp [ite_mul, sum_ite_eq']
  have h2 : ∑ s : Site, (if s ∈ regions x then p else 0) * G s = p * ∑ v ∈ regions x, G v := by
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, mul_sum]
  have h3 : ∑ s : Site, (if s = x + 1 then 1 - a - 6 * p else 0) * G s =
      (1 - a - 6 * p) * G (x + 1) := by
    simp [ite_mul, sum_ite_eq']
  unfold fill
  simp only [add_mul, sum_add_distrib]
  rw [h1, h2, h3]

theorem fill_lift (x : Site) (a a' p p' : ℚ) (haa : a ≤ a') (hpp : p ≤ p') (G : Site → ℚ)
    (hmono : ∀ v ∈ regions x, G (x + 1) ≤ G v) (hcen : G (x + 1) ≤ G x) :
    ∑ s, fill x a p s * G s ≤ ∑ s, fill x a' p' s * G s := by
  rw [fill_dot, fill_dot]
  have hs : 6 * G (x + 1) ≤ ∑ v ∈ regions x, G v := by
    have := sum_le_sum (s := regions x) (f := fun _ => G (x + 1)) (g := G) hmono
    simpa [sum_const, regionSize] using this
  nlinarith [mul_nonneg (sub_nonneg.2 haa) (sub_nonneg.2 hcen),
    mul_nonneg (sub_nonneg.2 hpp) (sub_nonneg.2 hs)]

theorem prod_mono (μ1 μ2 : H → Site → ℚ) (hn1 : ∀ h s, 0 ≤ μ1 h s) (hn2 : ∀ h s, 0 ≤ μ2 h s)
    (F : (H → Site) → ℚ)
    (hstep : ∀ h e0, ∑ s, μ1 h s * F (Function.update e0 h s) ≤
      ∑ s, μ2 h s * F (Function.update e0 h s)) :
    ∑ e : H → Site, (∏ h, μ1 h (e h)) * F e ≤ ∑ e : H → Site, (∏ h, μ2 h (e h)) * F e := by
  let mix : Finset H → H → Site → ℚ := fun R h => if h ∈ R then μ2 h else μ1 h
  have mixn : ∀ R h s, 0 ≤ mix R h s := by
    intro R h s
    simp only [mix]
    split_ifs
    · exact hn2 _ _
    · exact hn1 _ _
  have key : ∀ R : Finset H, ∑ e : H → Site, (∏ h, mix ∅ h (e h)) * F e ≤
      ∑ e : H → Site, (∏ h, mix R h (e h)) * F e := by
    intro R
    induction R using Finset.induction_on with
    | empty => exact le_rfl
    | insert h R hR ih =>
      refine ih.trans ?_
      let ν : (H → Site) → ℚ := fun e => ∏ j ∈ univ.erase h, mix R j (e j)
      have hν0 : ∀ e, 0 ≤ ν e := fun e => prod_nonneg fun j _ => mixn R j _
      have hνu : ∀ e s, ν (Function.update e h s) = ν e := fun e s =>
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      have e1 : ∀ e : H → Site, (∏ j, mix R j (e j)) * F e = ν e * μ1 h (e h) * F e := by
        intro e
        rw [← Finset.mul_prod_erase univ (fun j => mix R j (e j)) (mem_univ h)]
        have h0 : mix R h (e h) = μ1 h (e h) := by simp [mix, hR]
        beta_reduce
        rw [h0]
        simp only [ν]
        ring
      have e2 : ∀ e : H → Site, (∏ j, mix (insert h R) j (e j)) * F e =
          ν e * μ2 h (e h) * F e := by
        intro e
        rw [← Finset.mul_prod_erase univ (fun j => mix (insert h R) j (e j)) (mem_univ h)]
        have h1 : mix (insert h R) h (e h) = μ2 h (e h) := by simp [mix]
        have h2 : ∏ j ∈ univ.erase h, mix (insert h R) j (e j) = ν e :=
          prod_congr rfl fun j hj => by
            have hne : j ≠ h := ne_of_mem_erase hj
            simp [mix, hne]
        beta_reduce
        rw [h1, h2]
        ring
      calc ∑ e : H → Site, (∏ j, mix R j (e j)) * F e
          = ∑ e : H → Site, ν e * μ1 h (e h) * F e := sum_congr rfl fun e _ => e1 e
        _ ≤ ∑ e : H → Site, ν e * μ2 h (e h) * F e :=
          quiet_slot_step h ν hν0 hνu (μ1 h) (μ2 h) F (hstep h)
        _ = _ := (sum_congr rfl fun e _ => e2 e).symm
  have h0 : ∀ e : H → Site, ∏ h, mix ∅ h (e h) = ∏ h, μ1 h (e h) := fun e => by simp [mix]
  have h1 : ∀ e : H → Site, ∏ h, mix univ h (e h) = ∏ h, μ2 h (e h) := fun e => by simp [mix]
  have := key univ
  simpa only [h0, h1] using this

#print axioms fill_dot
#print axioms fill_lift
#print axioms prod_mono
end
end Short2755.Primary.RootGame.Alias29.Reentry
