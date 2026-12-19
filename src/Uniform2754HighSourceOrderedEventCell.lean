import Uniform2754HighSourceOrderedEventInduction
/-!
The whole cell (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `boundary_kerEval_coords` : `boundary_kerEval` with the route-only hypothesis `hHi` replaced by the coordinate form (`H i` independent of component `mF`, `t0 = 4 mF`), so `H i` may carry the Direct bits of earlier blocks.
* `block_step_coords` : `block_step` for it.
* `BlockStep` : all data and leaves of one block level (hypotheses of the block theorem, the class closure `hclosure`).
* `multiBlock` : blocks `0 .. M - 1` (each block `m` at `t0 = 4 m`, the first partial through its required days `Rd m`), tail `V M`; every level is `BoxIH`; the conclusion is `BoxIH` at block 0.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- **One boundary, coordinate form.**  As `boundary_kerEval`, with `hHi` replaced by independence of the component `m` of the block (`hw_of_coords`). -/
theorem boundary_kerEval_coords {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (s0 : Fin q → St) (zc : RE)
    (hcover : CoverBounds C (fun z => if z = zc then 1 else 0))
    (mF : Fin 11) (ht0 : t0 = 4 * mF.val)
    (H : Fin q → Ticket → Prop)
    (hHc : ∀ i (y y' : Ticket), y.1 = y'.1 → (Paths.splitRanks y.2).2 = (Paths.splitRanks y'.2).2 →
      (∀ j, j ≠ mF → (Paths.splitRanks y.2).1 j = (Paths.splitRanks y'.2).1 j) → (H i y ↔ H i y'))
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
    exact hw_of_coords x t0 mF ht0 (H i) (hHc i) (D i pat).W pat (hW i pat)
  · intro i z
    show probability (fun y => H i y ∧ outU k x t0 PS y = z) / probability (H i) = _
    rw [law_of_process (H i) (patOf x t0) (outU k x t0 PS) (D i) (hW i) (hout i) z]

/-- **The step of the induction at one block.** -/
theorem block_step_coords {q : ℕ} (Rd : Finset (Fin 4)) (pd : Fin 4 → Finset (Fin 4))
    (F : (Fin q → St) → ℚ) (F' : ℕ → ℚ)
    (hF : ∀ e, F e = F' (countC e)) (hF0 : ∀ e, 0 ≤ F e) (C : Res → ℚ) (hC : ∀ r, 0 ≤ C r)
    (Rw : Fin q → Pat → Rows) (s0 : Fin q → St) (zc : RE)
    (hcover : CoverBounds C (fun z => if z = zc then 1 else 0))
    (mF : Fin 11) (ht0 : t0 = 4 * mF.val)
    (H : Fin q → Ticket → Prop)
    (hHc : ∀ i (y y' : Ticket), y.1 = y'.1 → (Paths.splitRanks y.2).2 = (Paths.splitRanks y'.2).2 →
      (∀ j, j ≠ mF → (Paths.splitRanks y.2).1 j = (Paths.splitRanks y'.2).1 j) → (H i y ↔ H i y'))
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
  have hk := boundary_kerEval_coords k x t0 PS Rd pd F F' hF hF0 C hC Rw s0 zc hcover mF ht0 H hHc hPos hcone
    D hR hb h0 hs hpre h0W hW hout Rest' hIH
  have hprod : 0 < ∏ i, probability (H i) := Finset.prod_pos fun i _ => hPos i
  rw [historyProb]
  exact (div_le_iff₀ hprod).mp hk |>.trans (le_of_eq (mul_comm _ _))


/-- The step hypothesis of block `m`, discharged by `block_step_coords` (whose hypotheses are the leaves of the block). -/
def StepHyp {q : ℕ} (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site) (m : ℕ) (Rd : Finset (Fin 4))
    (H : Fin q → Ticket → Prop) (Cls' : (Fin q → Ticket → Prop) → Prop) (Rest' : Bucket q → Prop)
    (V' : (Fin q → Ticket → Prop) → ℚ) (Vm : ℚ) : Prop :=
  BoxIH Cls' Rest' V' →
    probability (fun b => history H b ∧ (BlockValid k x (4 * m) Rd b ∧ Rest' b)) ≤ probability (history H) * Vm

/-- **The whole cell.**  Blocks `0 .. M - 1` at the dates `4 m`; the first block is partial through its required days `Rd 0`; `V M` is the tail (`1` or the tail reserve);
`Rest m = BlockValid_m and Rest (m + 1)`; the step hypotheses are `block_step_coords` per block and box (class closure inside it). -/
theorem multiBlock {q : ℕ} (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site) (M : ℕ)
    (Rd : ℕ → Finset (Fin 4)) (Cls : ℕ → (Fin q → Ticket → Prop) → Prop) (Rest : ℕ → Bucket q → Prop)
    (V : ℕ → (Fin q → Ticket → Prop) → ℚ)
    (hRest : ∀ m, m < M → ∀ b, Rest m b ↔ (BlockValid k x (4 * m) (Rd m) b ∧ Rest (m + 1) b))
    (base : BoxIH (Cls M) (Rest M) (V M))
    (hstep : ∀ m, m < M → ∀ H, Cls m H → StepHyp k x PS m (Rd m) H (Cls (m + 1)) (Rest (m + 1)) (V (m + 1)) (V m H)) :
    BoxIH (Cls 0) (Rest 0) (V 0) := by
  refine multi_induct M Cls Rest V base fun m hm hnext H hH => ?_
  have h1 := hstep m hm H hH hnext
  have h2 : probability (fun b => history H b ∧ Rest m b) =
      probability (fun b => history H b ∧ (BlockValid k x (4 * m) (Rd m) b ∧ Rest (m + 1) b)) :=
    prob_congr fun b => by rw [hRest m hm b]
  rw [h2]
  exact h1

#print axioms boundary_kerEval_coords
#print axioms block_step_coords
#print axioms multiBlock
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
