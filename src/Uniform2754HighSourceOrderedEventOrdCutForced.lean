import Uniform2754HighSourceOrderedEventOrdCutSmall
/-!
The cut term with the cut site FORCED occupied (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdCutSmall (`cutB_le_cert_small`, `O2B_le_virtual`, `Z3_le_rel`, `Pf_eq_prod`).

Form (b) of the once-only flag bounds the first-occupied terms at a cut `c` whose cut site `c - 1` is a window site `x_k`
FORCED occupied: the term is `act (c - 1) * O2B u act c` (the occupied branch of `cutB`), without the open-line term `Z3 ... .1`.
`cutB_occ_le_cert_small` : under exactly the hypotheses of `cutB_le_cert_small` (so the same certificate table, the same `CB`/`VB`
clauses of OrdCertTableK3),
`act (c - 1) * O2B u act c <= act (c - 1) * th 0 * (Pf f 2048 0 * f 2048)`.
So the K3 table certifies the forced terms too: no new type, no CB variant; the forced bound is the `a_c * th_0` part of the standard one
(without the `1 +`), which is what matters when `a_c` is tiny.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem cutB_occ_le_cert_small {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (hf : ∀ j, j ≤ 2049 → 1 ≤ f j) (hth : ∀ j, j ≤ 2050 → 1 ≤ th j)
    (hO : ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) * th (j + 1) ≤
      th j * f j)
    (hE : ∀ j : ℕ, j ≤ 2048 → f (j + 1) + u * (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then act (c + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * th (j + 2) ≤
      f j * f (j + 1)) :
    act (c - 1) * O2B u act c ≤ act (c - 1) * th 0 * (Pf f 2048 0 * f 2048) := by
  set A : ℕ → ℚ := fun k => act (c + (k : ZMod 2049)) with hA
  set A' : ℕ → ℚ := fun j => if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0 with hA'
  have hA0 : ∀ j, 0 ≤ A j := fun j => hact _
  have hA'0 : ∀ j, 0 ≤ A' j := by
    intro j
    simp only [hA']
    split_ifs
    · exact hact _
    · exact zero_le_one
    · exact le_rfl
  have hO2 := O2B_le_virtual hu hu1 hA0 2048 0
  have hcg : Z3 u (Function.update A (0 + 2048) 1) 2049 0 = Z3 u A' 2049 0 := by
    rw [← Z3b_std, ← Z3b_std]
    apply Z3b_congr
    intro j _ hj
    by_cases h : j = 2048
    · subst h
      simp [hA']
    · rw [Function.update_of_ne (by omega)]
      have hj' : j < 2048 := by omega
      simp only [hA, hA', if_pos hj']
  rw [hcg] at hO2
  have hrel := Z3_le_rel hu hA'0 2049 0 (fun j _ hj => hf j (by omega)) (fun j _ hj => hth j (by omega))
    (fun j _ hj => hO j (by omega)) (fun j _ hj => hE j (by omega))
  have hPf : Pf f 2049 0 = Pf f 2048 0 * f 2048 := by
    rw [Pf_eq_prod, Pf_eq_prod, Finset.prod_range_succ]
  have hc1 := hact (c - 1)
  unfold O2B
  have hO1 : (Z3b u A (u, 1, 1) 2048 0).2.2 ≤ th 0 * (Pf f 2048 0 * f 2048) := by
    rw [← hPf]; exact hO2.trans hrel.2
  have h3 : act (c - 1) * (Z3b u A (u, 1, 1) 2048 0).2.2 ≤ act (c - 1) * (th 0 * (Pf f 2048 0 * f 2048)) :=
    mul_le_mul_of_nonneg_left hO1 hc1
  nlinarith [h3]

#print axioms cutB_occ_le_cert_small

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
