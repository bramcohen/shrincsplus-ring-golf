import Uniform2752FinalPProductCellBoundsB
import Alias29ContactsGridLinear

/-!
Statement and proofs; built by the lead before landing.

Statement first. `cellBoundsC`: `cellBoundsB` (on main, Uniform2752FinalPProductCellBoundsB) WITHOUT the hypothesis `hmean : rd k i (fun p => p.first) <= unitCap k * sum_j w j * L j 0`; the other hypotheses
(`hw0 hZ ha hb hab ht hwid hfeeAt lane`) and the three conclusions (cellMean, cellFee, cellDiag) are unchanged. Adapted from `cellBoundsB`; changes: `hmean` is proved.
Proof of `hmean` (the argument of the math worker): on the actual grid `rd k i` evaluates only at `p := actualGrid.cell k i b = physical k (succ_pos i) (b (k,i))`. `physicalLinear` (Alias29ContactsGridLinear 19) gives
`linearFee p = p.value id`; `linearFee p = p.repair + p.first` and `p.value id = mu.ev p.extra + mu.ev (p.pre.amount 0)` (`RootGame.add`, the decomposition of `amount extra` as in FromDrawsOffsetATrue 81-88), `p.repair = mu.ev p.extra`,
so `p.first = mu.ev (p.pre.amount 0) = ordFeeAt 0 p` (`fee_zero`, `amount_nn`): lemma `first_eq_of_linear` (over an arbitrary `Block p`, from `h : linearFee p = p.value id`, so nothing concrete is unfolded) and `first_eq_ordFeeAt0` (applied to `physicalLinear`); then `rd k i first = rd k i (ordFeeAt 0)` (`rd_first_eq`), and
`hfeeAt 0 le_rfl` with `lane j 0` (`Th_zero`) bounds it by `unitCap k * sum_j w j * L j 0`, as in the `first` step of the diagonal bound.
Open inputs: `hfeeAt`, `lane` (status (c)). Joint satisfiability: as `cellBoundsB`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

theorem first_eq_of_linear (p : Block) (h : Load.linearFee p = p.value id) :
    p.first = ordFeeAt 0 p := by
  have dec : ∀ i, p.pre.amount p.extra i = p.extra i + p.pre.amount (fun _ => 0) i := by
    intro i
    change p.extra i + ∑ j, p.pre.x j * p.pre.g j i =
      p.extra i + (0 + ∑ j, p.pre.x j * p.pre.g j i)
    rw [zero_add]
  have e1 : Load.linearFee p = p.μ.ev p.extra + p.first := rfl
  have e2 : p.value id = p.μ.ev (fun i => p.extra i + p.pre.amount (fun _ => 0) i) :=
    congrArg p.μ.ev (funext dec)
  rw [RootGame.add] at e2
  have e3 : ordFeeAt 0 p = p.μ.ev (fun i => p.pre.amount (fun _ => 0) i) :=
    congrArg p.μ.ev (funext fun c => Draw2754P.DiagLemmas.fee_zero (amount_nn p c))
  rw [e3]
  linarith only [h, e1, e2]

theorem first_eq_ordFeeAt0 (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n) :
    (physical k hn b).first = ordFeeAt 0 (physical k hn b) :=
  first_eq_of_linear _ (physicalLinear k hn b)

theorem rd_congr (k : Fin 3) (i : Fin 28) (f g : Block → ℚ)
    (h : ∀ b, f (actualGrid.cell k i b) = g (actualGrid.cell k i b)) : rd k i f = rd k i g := by
  unfold rd
  exact le_antisymm (RootGame.mono _ fun b => (h b).le) (RootGame.mono _ fun b => (h b).ge)

theorem rd_first_eq (k : Fin 3) (i : Fin 28) :
    rd k i (fun p => p.first) = rd k i (ordFeeAt 0) :=
  rd_congr k i _ _ fun b => first_eq_ordFeeAt0 k (Nat.succ_pos i.val) (b (k,i))

variable {C : Type} [Fintype C] {ι : Type} [Fintype ι]

theorem cellBoundsC (k : Fin 3) (i : Fin 28) (w : ι → ℚ) (ν : ι → Law C) (Z : ι → C → ℚ) (L : ι → ℕ → ℚ)
    (a b t16 : ℚ) (hw0 : ∀ j, 0 ≤ w j) (hZ : ∀ j c, 0 ≤ Z j c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (hfeeAt : ∀ θ : ℚ, 0 ≤ θ → rd k i (ordFeeAt θ) ≤ ∑ j, w j * fee1 (ν j) (Z j) θ)
    (lane : ∀ j r, r ≤ 48 → fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * L j 0 ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * Phi a b (L j) 0 ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * qCell a b L w := by
  have hmean : rd k i (fun p => p.first) ≤ Load.unitCap k * ∑ j, w j * L j 0 := by
    rw [rd_first_eq]
    have h0 := hfeeAt 0 le_rfl
    have S : ∑ j, w j * fee1 (ν j) (Z j) 0 ≤ Load.unitCap k * ∑ j, w j * L j 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have l0 := lane j 0 (by norm_num)
      rw [Th_zero] at l0
      calc w j * fee1 (ν j) (Z j) 0 ≤ w j * (Load.unitCap k * L j 0) :=
            mul_le_mul_of_nonneg_left l0 (hw0 j)
        _ = Load.unitCap k * (w j * L j 0) := by ring
    exact h0.trans S
  exact cellBoundsB k i w ν Z L a b t16 hw0 hZ ha hb hab ht hwid hfeeAt hmean lane

#print axioms first_eq_of_linear
#print axioms first_eq_ordFeeAt0
#print axioms rd_congr
#print axioms rd_first_eq
#print axioms cellBoundsC
end
end Short2755.Primary.RootGame.Alias29.Reentry
