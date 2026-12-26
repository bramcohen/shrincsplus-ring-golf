import Uniform2752FinalPProductCellBounds

/-!
Statement and proofs; built by the lead before landing.

Statement first. `cellBoundsB`: the three per-cell bounds of one Product cell `(k,i)` with the corrected root hypothesis (math worker A35), over abstract data.
Adapted from `Uniform2752FinalPProductCellBounds` (`cellBounds`, `root_fee`, `root_diag`, `qRoot`; `fee1`, `fee1_secant`, `Th`, `Th_shift`, `Phi`, `rd`, `tableRead_eq`, `rd_add`, on main); changes:
(a) the diagonal is no longer a per-root identity (`diagAt` is not convex, so `hdiag` with per-root `qRoot` is false): the block-level facts `ordDiag_le_zero : ordDiag p <= ordFeeAt 0 p / 2` and
`ordDiag_le_env : ordDiag p <= ordFeeAt (l * width) p / (2 - l)` (`l = (1/2)^d`, `0 < l <= 1`; `diagAt_le_half`, `fee_zero`, `diagAt_le_env` pointwise on the block's ordinary amounts, `RootGame.mono`, `RootGame.div`) are applied to the cell read with ONE cell-wide `d < 16`,
and the min over `d` sits outside the `w`-sum: `qCell a b L w := min ((sum_j w j * L j 0)/2) (inf'_{d<16} (sum_j w j * Phi a b (L j) d) / (2 - (1/2)^d))`;
(b)+(a) `hfee` (`=`), `hdiag` collapse into the single cell inequality `hfeeAt : forall theta >= 0, rd k i (ordFeeAt theta) <= sum_j w j * fee1 (nu j) (Z j) theta` with `ordFeeAt theta p := p.mu.ev (fun c => Moment.fee theta (p.pre.amount (fun _ => 0) c))`
(`ordFee0 = ordFeeAt width` by `rfl`; `fee_split` over routes is subadditive, so `<=`); (c) `hrep` is not a hypothesis: `repair_read : rd k i (fun p => p.repair) = repairRate k i` is `tableRead_eq` with `integratedRepair` (Alias29ContactsGridDirect);
`hmean : rd k i (fun p => p.first) <= unitCap k * sum_j w j * L j 0` stays a hypothesis (`first` is the sum of the `x_j m_j` bounds, which is not `ordFeeAt 0`, so `hfeeAt 0` does not give it); the lane hypothesis is unchanged.
Also `root_fee_env`: `fee1 nu Z ((1/2)^d * width) <= cap * Phi a b L d` for `d <= 15` (the `key` step of `root_diag`, as a lemma).
Conclusions: `cellMean : tableRead Load.linearFee k i <= repairRate k i + unitCap k * sum_j w j * L j 0`; `cellFee : tableRead trueDirectFee k i <= repairRate k i + unitCap k * sum_j w j * Phi a b (L j) 0`; `cellDiag : rd k i ordDiag <= unitCap k * qCell a b L w`.
Open inputs: `hfeeAt`, `hmean` (status (c): physical items 11-12 and the root decomposition) and `lane` (the checked lane table). Joint satisfiability: `L j r := fee1 (nu j) (Z j) (Th t16 r) / unitCap k` makes `lane` `le_rfl` when `unitCap k > 0`; `hfeeAt` is the (subadditive) route split.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def ordFeeAt (θ : ℚ) (p : Block) : ℚ :=
  p.μ.ev (fun c => Moment.fee θ (p.pre.amount (fun _ => 0) c))

theorem ordFee0_eq_at : Draw2754P.ordFee0 = ordFeeAt Moment.width := rfl

theorem amount_nn (p : Block) (c : p.I) : 0 ≤ p.pre.amount (fun _ => 0) c :=
  add_nonneg le_rfl (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j c))

theorem ordDiag_le_zero (p : Block) : Draw2754P.ordDiag p ≤ ordFeeAt 0 p / 2 := by
  unfold Draw2754P.ordDiag ordFeeAt
  rw [← RootGame.div]
  refine RootGame.mono p.μ fun c => ?_
  show Draw2754P.diagAt Moment.width (p.pre.amount (fun _ => 0) c) ≤
    Moment.fee 0 (p.pre.amount (fun _ => 0) c) / 2
  rw [Draw2754P.DiagLemmas.fee_zero (amount_nn p c)]
  exact Draw2754P.DiagLemmas.diagAt_le_half (by decide +kernel : (0:ℚ) < Moment.width) (amount_nn p c)

theorem ordDiag_le_env (p : Block) {l : ℚ} (hl : 0 < l) (hl1 : l ≤ 1) :
    Draw2754P.ordDiag p ≤ ordFeeAt (l * Moment.width) p / (2 - l) := by
  unfold Draw2754P.ordDiag ordFeeAt
  rw [← RootGame.div]
  exact RootGame.mono p.μ fun c =>
    Draw2754P.DiagLemmas.diagAt_le_env (by decide +kernel : (0:ℚ) < Moment.width) hl hl1 (amount_nn p c)

theorem rd_mono (k : Fin 3) (i : Fin 28) {f g : Block → ℚ} (h : ∀ p, f p ≤ g p) : rd k i f ≤ rd k i g := by
  unfold rd
  exact RootGame.mono _ fun b => h _

theorem rd_div (k : Fin 3) (i : Fin 28) (f : Block → ℚ) (c : ℚ) :
    rd k i (fun p => f p / c) = rd k i f / c := by
  unfold rd
  exact RootGame.div _ _ _

theorem repair_read (k : Fin 3) (i : Fin 28) : rd k i (fun p => p.repair) = repairRate k i := by
  rw [← tableRead_eq]
  unfold tableRead repairRate
  exact integratedRepair k (Nat.succ_pos i.val)

variable {C : Type} [Fintype C] {ι : Type} [Fintype ι]

theorem Th_zero (t16 : ℚ) : Th t16 0 = 0 := by unfold Th; simp

theorem root_fee_env (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) (L : ℕ → ℚ) (cap a b t16 : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (lane : ∀ r, r ≤ 48 → fee1 ν Z (Th t16 r) ≤ cap * L r) {d : ℕ} (hd : d ≤ 15) :
    fee1 ν Z (((1:ℚ)/2)^d * Moment.width) ≤ cap * Phi a b L d := by
  obtain ⟨s1,s2⟩ := Th_shift t16 hd
  have e : ((1:ℚ)/2)^d * Moment.width = a * Th t16 (16-d) + b * Th t16 (17-d) := by
    rw [← s1,← s2,← hwid]; ring
  rw [e]
  have t1 : 0 < Th t16 (16-d) := by rw [← s1]; positivity
  have t2 : 0 < Th t16 (17-d) := by rw [← s2]; positivity
  have sec := fee1_secant ν Z hZ t1 t2 ha hb hab
  have l1 := lane (16-d) (by omega)
  have l2 := lane (17-d) (by omega)
  refine sec.trans ?_
  unfold Phi
  nlinarith [mul_le_mul_of_nonneg_left l1 ha, mul_le_mul_of_nonneg_left l2 hb]

def qCell (a b : ℚ) (L : ι → ℕ → ℚ) (w : ι → ℚ) : ℚ :=
  min ((∑ j, w j * L j 0) / 2)
    (Finset.inf' (Finset.range 16) ⟨0,by simp⟩ (fun d => (∑ j, w j * Phi a b (L j) d) / (2 - ((1:ℚ)/2)^d)))

theorem cellBoundsB (k : Fin 3) (i : Fin 28) (w : ι → ℚ) (ν : ι → Law C) (Z : ι → C → ℚ) (L : ι → ℕ → ℚ)
    (a b t16 : ℚ) (hw0 : ∀ j, 0 ≤ w j) (hZ : ∀ j c, 0 ≤ Z j c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, w j * fee1 (ν j) (Z j) θ)
    (hmean : rd k i (fun p => p.first) ≤ Load.unitCap k * ∑ j, w j * L j 0)
    (lane : ∀ j r, r ≤ 48 → fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * L j 0 ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * Phi a b (L j) 0 ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * qCell a b L w := by
  have hc : 0 ≤ Load.unitCap k := Load.capPos k
  have hW : (0:ℚ) < Moment.width := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [tableRead_eq]
    have : rd k i Load.linearFee = rd k i (fun p => p.repair) + rd k i (fun p => p.first) :=
      rd_add k i (fun p => p.repair) (fun p => p.first)
    rw [this,repair_read]
    exact add_le_add le_rfl hmean
  · rw [tableRead_eq]
    have : rd k i Draw2754P.trueDirectFee = rd k i (fun p => p.repair) + rd k i Draw2754P.ordFee0 :=
      rd_add k i (fun p => p.repair) Draw2754P.ordFee0
    rw [this,repair_read]
    refine add_le_add le_rfl ?_
    refine (hfeeAt Moment.width hW.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := root_fee (ν j) (Z j) (hZ j) (L j) (Load.unitCap k) a b t16 ha hb hab ht hwid (lane j)
    calc w j * fee1 (ν j) (Z j) Moment.width ≤ w j * (Load.unitCap k * Phi a b (L j) 0) :=
          mul_le_mul_of_nonneg_left this (hw0 j)
      _ = Load.unitCap k * (w j * Phi a b (L j) 0) := by ring
  · have first : rd k i Draw2754P.ordDiag ≤ Load.unitCap k * ((∑ j, w j * L j 0) / 2) := by
      have A := (rd_mono k i (f := Draw2754P.ordDiag) (g := fun p => ordFeeAt 0 p / 2) (fun p => ordDiag_le_zero p)).trans_eq (rd_div k i (ordFeeAt 0) 2)
      have h0 := hfeeAt 0 le_rfl
      have S : ∑ j, w j * fee1 (ν j) (Z j) 0 ≤ Load.unitCap k * ∑ j, w j * L j 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have l0 := lane j 0 (by norm_num)
        rw [Th_zero] at l0
        calc w j * fee1 (ν j) (Z j) 0 ≤ w j * (Load.unitCap k * L j 0) :=
              mul_le_mul_of_nonneg_left l0 (hw0 j)
          _ = Load.unitCap k * (w j * L j 0) := by ring
      have := h0.trans S
      linarith
    have second : rd k i Draw2754P.ordDiag ≤ Load.unitCap k * Finset.inf' (Finset.range 16) ⟨0,by simp⟩
        (fun d => (∑ j, w j * Phi a b (L j) d) / (2 - ((1:ℚ)/2)^d)) := by
      have key : ∀ d ∈ Finset.range 16, rd k i Draw2754P.ordDiag ≤
          Load.unitCap k * ((∑ j, w j * Phi a b (L j) d) / (2 - ((1:ℚ)/2)^d)) := by
        intro d hd
        have hd15 : d ≤ 15 := by have := Finset.mem_range.mp hd; omega
        have hl : (0:ℚ) < ((1:ℚ)/2)^d := by positivity
        have hl1 : ((1:ℚ)/2)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : (0:ℚ) < 2 - ((1:ℚ)/2)^d := by linarith
        have A := (rd_mono k i (f := Draw2754P.ordDiag)
          (g := fun p => ordFeeAt (((1:ℚ)/2)^d * Moment.width) p / (2 - ((1:ℚ)/2)^d))
          (fun p => ordDiag_le_env p hl hl1)).trans_eq
          (rd_div k i (ordFeeAt (((1:ℚ)/2)^d * Moment.width)) (2 - ((1:ℚ)/2)^d))
        have A' := (le_div_iff₀ h2).mp A
        have B : rd k i (ordFeeAt (((1:ℚ)/2)^d * Moment.width)) ≤
            Load.unitCap k * ∑ j, w j * Phi a b (L j) d := by
          refine (hfeeAt _ (mul_nonneg hl.le hW.le)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have := root_fee_env (ν j) (Z j) (hZ j) (L j) (Load.unitCap k) a b t16 ha hb hab ht hwid (lane j) hd15
          calc w j * fee1 (ν j) (Z j) (((1:ℚ)/2)^d * Moment.width) ≤ w j * (Load.unitCap k * Phi a b (L j) d) :=
                mul_le_mul_of_nonneg_left this (hw0 j)
            _ = Load.unitCap k * (w j * Phi a b (L j) d) := by ring
        rw [← mul_div_assoc,le_div_iff₀ h2]
        exact A'.trans B
      obtain ⟨d,hd,hmin⟩ := Finset.exists_mem_eq_inf' (s := Finset.range 16) ⟨0,by simp⟩
        (fun d => (∑ j, w j * Phi a b (L j) d) / (2 - ((1:ℚ)/2)^d))
      rw [hmin]
      exact key d hd
    unfold qCell
    rcases min_choice ((∑ j, w j * L j 0) / 2) (Finset.inf' (Finset.range 16) ⟨0,by simp⟩
      (fun d => (∑ j, w j * Phi a b (L j) d) / (2 - ((1:ℚ)/2)^d))) with h | h
    · rw [h]; exact first
    · rw [h]; exact second

#print axioms ordDiag_le_zero
#print axioms ordDiag_le_env
#print axioms repair_read
#print axioms root_fee_env
#print axioms cellBoundsB
end
end Short2755.Primary.RootGame.Alias29.Reentry
