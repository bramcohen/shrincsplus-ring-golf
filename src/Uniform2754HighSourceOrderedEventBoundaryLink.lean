import Uniform2754HighSourceOrderedEventBoundary
/-!
One boundary, wired to the day-coverage identity (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `GSupp` : the support of the integrand `GfunP` on outcome vectors (every required day with fewer than two pinned helpers has a Direct resolver).
* `GfunP_elim_pos` / `GfunP_elim_neg` : `GfunP` of an outcome vector with a cover point is `F (end statuses)` on the support and `0` off it.
* `boundary_le` : `P(history H ∧ BlockValid_m ∧ Rest) ≤ avg(ind (history H b) * GfunP ...)`, from `box_step` and `dayCover_pointwise`; the hypothesis `IH` is the induction hypothesis of the next
  block for the boxes `H_i ∧ outU = f_i` (the class closure is inside it).
* `boundary_kerEval` : the `realBlock_le` chain with `Rest`: `P(history H ∧ BlockValid_m ∧ Rest) / ∏ P(H i) ≤ kerEvalP Rd pd F' C (Lh Rw (patLaw x t0) s0)`, with `F e = F' (countC e)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- The support of `GfunP` on outcome vectors. -/
def GSupp {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4)) (zc : RE) (g : Fin q → RE) : Prop :=
  resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd (fun i => (g i).e) d))
    (fun o => (Option.elim o zc g).r)

theorem GfunP_elim_pos {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (zc : RE) (g : Fin q → RE) (h : GSupp Rd pd zc g) :
    GfunP Rd pd F (fun o => Option.elim o zc g) = F (fun i => (g i).e) := by
  unfold GfunP Gfun
  have h' : resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd
      (fun i => ((fun o => Option.elim o zc g) (some i)).e) d)) (fun o => ((fun o => Option.elim o zc g) o).r) := h
  rw [if_pos h', one_mul]
  rfl

theorem GfunP_elim_neg {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (zc : RE) (g : Fin q → RE) (h : ¬ GSupp Rd pd zc g) :
    GfunP Rd pd F (fun o => Option.elim o zc g) = 0 := by
  unfold GfunP Gfun
  have h' : ¬ resolvedEvent (Rd.filter (fun d => ¬ 2 ≤ pinN pd
      (fun i => ((fun o => Option.elim o zc g) (some i)).e) d)) (fun o => ((fun o => Option.elim o zc g) o).r) := h
  rw [if_neg h', zero_mul]

theorem boundary_le {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (hF0 : ∀ e, 0 ≤ F e) (H : Fin q → Ticket → Prop)
    (hcone : ConeCounted k x t0 PS Rd pd H) (zc : RE) (Rest : Bucket q → Prop)
    (IH : ∀ f : Fin q → RE, GSupp Rd pd zc f →
      probability (fun b => history (fun i y => H i y ∧ outU k x t0 PS y = f i) b ∧ Rest b) ≤
        probability (history (fun i y => H i y ∧ outU k x t0 PS y = f i)) * F (fun i => (f i).e)) :
    probability (fun b => history H b ∧ BlockValid k x t0 Rd b ∧ Rest b) ≤
      avg (fun b : Bucket q => Masks.ind (history H b) *
        GfunP Rd pd F (fun o => Option.elim o zc (fun i => outU k x t0 PS (b i)))) := by
  classical
  have hbs := box_step (A := GSupp Rd pd zc) H (fun b => BlockValid k x t0 Rd b) Rest
    (outU k x t0 PS) (fun f => F (fun i => (f i).e)) (fun f => hF0 _)
    (fun b hb hv => dayCover_pointwise k x t0 PS Rd pd H hcone zc b hb hv) IH
  refine hbs.trans (le_of_eq ?_)
  congr 1
  funext b
  congr 1
  by_cases h : GSupp Rd pd zc (fun i => outU k x t0 PS (b i))
  · rw [if_pos h, GfunP_elim_pos Rd pd F zc _ h]
  · rw [if_neg h, GfunP_elim_neg Rd pd F zc _ h]

/-- **One boundary, end to end.**  `realBlock_le` with the rest of the cell. -/
theorem boundary_kerEval {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (s0 : Fin q → St) (zc : RE)
    (hcover : CoverBounds C (fun z => if z = zc then 1 else 0))
    (H : Fin q → Ticket → Prop) (hHi : ∀ i y y', y.1 = y'.1 → (H i y ↔ H i y'))
    (hPos : ∀ i, 0 < probability (H i))
    (hcone : ConeCounted k x t0 PS Rd pd H)
    {Hp : Fin q → Pat → Type} [∀ i pat, Fintype (Hp i pat)] [∀ i pat, DecidableEq (Hp i pat)]
    (D : ∀ i pat, CondData Ticket (Hp i pat))
    (hR : ∀ i pat, (Rw i pat).Good)
    (hb : ∀ i pat, TrueStepBounds (D i pat).step (Rw i pat) pat)
    (h0 : ∀ i pat, Hp i pat) (hs : ∀ i pat, (D i pat).stat (h0 i pat) = s0 i)
    (hpre : ∀ i pat, (D i pat).pre (h0 i pat) = emptyRes)
    (h0W : ∀ i pat y, (D i pat).W y → (D i pat).hist 0 y = h0 i pat)
    (hW : ∀ i pat y, (D i pat).W y ↔ H i y ∧ patOf x t0 y = pat)
    (hout : ∀ i pat y, (D i pat).W y →
      outU k x t0 PS y = ⟨(D i pat).pre ((D i pat).hist 4 y), (D i pat).stat ((D i pat).hist 4 y)⟩)
    (Rest : Bucket q → Prop)
    (IH : ∀ f : Fin q → RE, GSupp Rd pd zc f →
      probability (fun b => history (fun i y => H i y ∧ outU k x t0 PS y = f i) b ∧ Rest b) ≤
        probability (history (fun i y => H i y ∧ outU k x t0 PS y = f i)) * F (fun i => (f i).e)) :
    probability (fun b => history H b ∧ BlockValid k x t0 Rd b ∧ Rest b) / ∏ i, probability (H i) ≤
      kerEvalP (q := q) Rd pd F' C (Lh Rw (patLaw x t0) s0) := by
  obtain ⟨hPb, _⟩ := dayCover_hPb k x t0 PS Rd pd F hF0 H hcone zc hPos
  have hprod : 0 < ∏ i, probability (H i) := Finset.prod_pos fun i _ => hPos i
  refine (div_le_div_of_nonneg_right (boundary_le k x t0 PS Rd pd F hF0 H hcone zc Rest IH)
    hprod.le).trans ?_
  have hbox := bucketLawP_of_box Rd pd F C H (outU k x t0 PS) zc hcover hPos _ hPb
  refine eventBlockDominance Rd pd F F' hF hF0 C hC Rw (patLaw x t0) (patLaw_nonneg x t0) s0 _ _
    H D hR hb h0 hs hpre h0W hPos ?_ ?_ hbox
  · intro i pat
    exact hw_of_route x t0 (H i) (hHi i) (D i pat).W pat (hW i pat)
  · intro i z
    show probability (fun y => H i y ∧ outU k x t0 PS y = z) / probability (H i) = _
    rw [law_of_process (H i) (patOf x t0) (outU k x t0 PS) (D i) (hW i) (hout i) z]

#print axioms boundary_le
#print axioms boundary_kerEval
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
