import Uniform2754HighSourceOrderedEventBoundaryLink
/-!
The induction over blocks (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `BoxIH Cls Rest V` : the statement of one block level: every box `H` of the class `Cls` satisfies `P(history H ∧ Rest) ≤ P(history H) * V H`.
* `multi_induct` : downward induction over the blocks `M, M-1, ..., 0`: base `BoxIH` at `M`, step `BoxIH (m+1) → BoxIH m`.
* `block_step` : the step for one block, from `boundary_kerEval`: with `Rest m = BlockValid_m ∧ Rest (m+1)`, the next level `BoxIH` for the boxes `H_i ∧ outU = f_i`
  (class closure `hclosure`, value `F (end statuses)` equal to the next level value) gives `P(history H ∧ BlockValid_m ∧ Rest (m+1)) ≤ P(history H) * kerEvalP ...`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

/-- One block level of the induction. -/
def BoxIH {q : ℕ} (Cls : (Fin q → Ticket → Prop) → Prop) (Rest : Bucket q → Prop)
    (V : (Fin q → Ticket → Prop) → ℚ) : Prop :=
  ∀ H, Cls H → probability (fun b => history H b ∧ Rest b) ≤ probability (history H) * V H

theorem multi_induct {q : ℕ} (M : ℕ) (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (Rest : ℕ → Bucket q → Prop) (V : ℕ → (Fin q → Ticket → Prop) → ℚ)
    (base : BoxIH (Cls M) (Rest M) (V M))
    (step : ∀ m, m < M → BoxIH (Cls (m + 1)) (Rest (m + 1)) (V (m + 1)) →
      BoxIH (Cls m) (Rest m) (V m)) :
    BoxIH (Cls 0) (Rest 0) (V 0) := by
  have key : ∀ j, j ≤ M → BoxIH (Cls (M - j)) (Rest (M - j)) (V (M - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using base
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : M - (j + 1) + 1 = M - j := by omega
      have h3 := step (M - (j + 1)) (by omega)
      rw [h2] at h3
      exact h3 h1
  have := key M le_rfl
  simpa using this

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- **The step of the induction at one block.** -/
theorem block_step {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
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
    (Cls' : (Fin q → Ticket → Prop) → Prop) (Rest' : Bucket q → Prop)
    (V' : (Fin q → Ticket → Prop) → ℚ) (hnext : BoxIH Cls' Rest' V')
    (hclosure : ∀ f : Fin q → RE, GSupp Rd pd zc f →
      Cls' (fun i y => H i y ∧ outU k x t0 PS y = f i) ∧
        V' (fun i y => H i y ∧ outU k x t0 PS y = f i) = F (fun i => (f i).e)) :
    probability (fun b => history H b ∧ (BlockValid k x t0 Rd b ∧ Rest' b)) ≤
      probability (history H) * kerEvalP (q := q) Rd pd F' C (Lh Rw (patLaw x t0) s0) := by
  have hIH : ∀ f : Fin q → RE, GSupp Rd pd zc f →
      probability (fun b => history (fun i y => H i y ∧ outU k x t0 PS y = f i) b ∧ Rest' b) ≤
        probability (history (fun i y => H i y ∧ outU k x t0 PS y = f i)) * F (fun i => (f i).e) := by
    intro f hf
    obtain ⟨hc, hv⟩ := hclosure f hf
    have := hnext _ hc
    rwa [hv] at this
  have hk := boundary_kerEval k x t0 PS Rd pd F F' hF hF0 C hC Rw s0 zc hcover H hHi hPos hcone
    D hR hb h0 hs hpre h0W hW hout Rest' hIH
  have hprod : 0 < ∏ i, probability (H i) := Finset.prod_pos fun i _ => hPos i
  rw [historyProb]
  exact (div_le_iff₀ hprod).mp hk |>.trans (le_of_eq (mul_comm _ _))

#print axioms multi_induct
#print axioms block_step
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
