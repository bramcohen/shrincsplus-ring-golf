import Uniform2752FinalPFundedOffPoint36
import Uniform2752FinalPTopPoint36

/-! Statement and proofs; built by the lead before landing.

Statement first. At `point2752` (K = 5713, `P.h = 197`), with the re-tuned values `cap = 21156`, `heavy = 1195`, `lin = 40000`, `L = 19573`, `F = 36/100`:
`rowOkG_36b_G .. rowOkG_36b_O : RowOkG 21156 1195 40000 19573 D (36/100) tightX r` (nine closed rows, each `unfold RowOkG; decide +kernel`),
`validAtOff_point2752_36b : FundedOff.ValidAtOff point2752 Dpt Fpt36 19573 21156 1195 40000`, and
`witnessed_point2752_36b`: `witnessed_point2752_at` at `Fo := Fpt36`, `cap = 21156`, `heavy = 1195` with `total : a + dd <= 21156`, `hd : dd <= 1195`,
`hc : c <= (36/100 * 19573)/10^6` and the other hypotheses as in `witnessed_point2752_36` (`hcap : 21156 <= 21423`, `hheavy : 1195 <= 1850` by `norm_num`).

Adapted from Uniform2752FinalPFundedOffPoint36 and Uniform2752FinalPTopPoint36; changes: `cap 21150 -> 21156`, `heavy 1150 -> 1195` in the nine rows,
the validity theorem and the final statement; `Fpt36`, `Fpt36_eq`, `Dpt`, `Dpt_X`, `rowOkG_X` machinery and the generic bridge reused unchanged.
Why: the math worker's scaled totals give regular 19,960.29 and high 1,194.52, so `dd = 1195` and `a + dd = 21,156`.

Numeric truth: claimed by primary (all nine rows pass, tightH +59.50); NOT verified by me. A failing row would be a finding, not an error in a statement.
Hypotheses of the final statement are those of `witnessed_point2752_36` with the two literals changed (statuses as there). The instance is a closed literal
for the validity part; joint satisfiability of the open inputs is not claimed.
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointG
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)

theorem rowOkG_36b_G : RowOkG 21156 1195 40000 19573 (953/1000) (36/100) tightG (1) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_H : RowOkG 21156 1195 40000 19573 (95/100) (36/100) tightH (1011/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_I : RowOkG 21156 1195 40000 19573 (956/1000) (36/100) tightI (1035/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_J : RowOkG 21156 1195 40000 19573 (973/1000) (36/100) tightJ (1093/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_K : RowOkG 21156 1195 40000 19573 (944/1000) (36/100) tightK (1222/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_L : RowOkG 21156 1195 40000 19573 cutoff5713 (36/100) tightL (1464/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_M : RowOkG 21156 1195 40000 19573 cutoff5713 (36/100) tightM (1884/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_N : RowOkG 21156 1195 40000 19573 cutoff5713 (36/100) tightN (2425/1000) := by
  unfold RowOkG
  decide +kernel

theorem rowOkG_36b_O : RowOkG 21156 1195 40000 19573 cutoff5713 (36/100) tightO (3114/1000) := by
  unfold RowOkG
  decide +kernel

theorem validAtOff_point2752_36b :
    Alias29.Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fpt36 19573 21156 1195 40000 := by
  intro w r h
  simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_G, Fpt36_eq]; exact rowOkG_36b_G)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_H, Fpt36_eq]; exact rowOkG_36b_H)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_I, Fpt36_eq]; exact rowOkG_36b_I)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_J, Fpt36_eq]; exact rowOkG_36b_J)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_K, Fpt36_eq]; exact rowOkG_36b_K)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_L, Fpt36_eq]; exact rowOkG_36b_L)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_M, Fpt36_eq]; exact rowOkG_36b_M)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_N, Fpt36_eq]; exact rowOkG_36b_N)
  · exact valid_of_rowOkG 21156 1195 40000 19573 Dpt Fpt36 _ _ (by rw [Dpt_O, Fpt36_eq]; exact rowOkG_36b_O)

#print axioms validAtOff_point2752_36b
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36b {P : Reentry.Plan} (cert : Reentry.Certified P) {a dd : ℚ}
    (total : a+dd ≤ 21156) (hd : dd ≤ 1195)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) ≤ dd/10^6)
    {I J : Type} [Fintype I] [Fintype J]
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual point2752 6 I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessed_point2752_at keys fail pay Q actual Fpt36 validAtOff_point2752_36b (by norm_num) (by norm_num)
    cert total hd hm hr hh quoteDiag cellDiag c hcol (fun w => by rw [Fpt36_eq]; exact hc) low e

#print axioms witnessed_point2752_36b
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
