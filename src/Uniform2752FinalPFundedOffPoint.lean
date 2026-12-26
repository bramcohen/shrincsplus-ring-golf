import Uniform2752FinalPFundedOffPointA

/-! Statement and proofs; built by the lead before landing.

Module B of the numeric check of `Draw2754P.FundedOff.ValidAtOff` (Uniform2752FinalPFundedOffset) at the 2,752 scan point
`point2752` (K = 5713, `P.h = 197`): row K, the per-row offset function, and the assembled
`validAtOff_point2752 : FundedOff.ValidAtOff point2752 Dpt Fpt 19573 21423 1850 40000`
(`cap = 21423`, `heavy = 1850`, `lin = 40000`, `L = 19573`).

ADAPTED from Uniform2752FinalPFundedOffPointA (`RowOk`, `rowOk_G .. rowOk_J`, `rowOk_L .. rowOk_O`, `valid_of_rowOk`; `rowOk_K` is
written in exactly the shape of `rowOk_L`) and from Uniform2752FinalPFundedPoint4 (`validAt_point2752_cap15000`: `intro w r h`, the
nine-member case split on `AllRows.rows`, one row condition per case).

Changes: (1) `rowOk_K : RowOk (944/1000) (28/100) tightK (1222/1000)` by `decide +kernel`. (2) The offset `Dpt : Row -> ℚ` is an
if-chain on row equality (explicit `Classical.propDecidable` instances, since Row has no DecidableEq): tightG 953/1000, tightH 95/100, tightI 956/1000, tightJ 973/1000, tightK 944/1000,
else `cutoff5713` (rows L to O). `Row` has no `DecidableEq`, so the row inequalities come from the `excess` fields: `ex<X>` records
the literal `tight<X>.excess = <n>/100000/2^127` (by `rfl`, `{G with excess := ..}` reduces definitionally), `ne_of_ex` turns
two distinct literals into `a ≠ b`, and `ne_<X>_<Y>` (X later than Y in G, H, I, J, K) are closed by `norm_num`; `Dpt_<X>`
unfold the chain by `rw [@if_neg .., @if_pos ..] with the same explicit instances`. (3) `Fpt := fun _ => 28/100`. (4) `validAtOff_point2752` is the nine-case
proof, each case `valid_of_rowOk Dpt Fpt _ _ (rowOk_<X> after rw [Dpt_<X>, Fpt_eq])`. (5) The side conditions of `windowOffset`
(`hdPos`, `hdb`) at these D: `Dpt_pos_<X>` (0 < Dpt) and `Dpt_le_<X>` (`Dpt <= cutoff5713`, and `cutoff point2752 = cutoff5713`
by `cutoff_point2752` of PointA; `cutoff5713 = 5713/4002 * (78/100) ~ 1.1135`, via `cutoff5713_val`, `Moment.width = 78/100` by `rfl`).

Literals not functions of the scan point: the offsets, `F = 28/100`, `L = 19573`, `cap`, `heavy`, `lin`, the nine ratios from `AllRows.rows`.

Numeric truth: `rowOk_K` and the nine rows rest on primary's diagnostics DiagOff3, DiagOff4, DiagOff5 at exactly these parameters
(DiagOff5: row K passes at D = 944/1000). A failing row would be a finding, not an error in a statement.

Named hypotheses: none. Joint satisfiability: every statement is a closed literal. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)

theorem rowOk_K : RowOk (944/1000) (28/100) tightK (1222/1000) := by
  unfold RowOk
  decide +kernel

theorem ne_of_ex {a b : Row} {p q : ℚ} (ha : a.excess = p) (hb : b.excess = q) (h : p ≠ q) : a ≠ b :=
  fun e => h (ha.symm.trans ((congrArg Row.excess e).trans hb))

theorem exG : tightG.excess = 1351/100000/2^127 := rfl
theorem exH : tightH.excess = 1531/100000/2^127 := rfl
theorem exI : tightI.excess = 1643/100000/2^127 := rfl
theorem exJ : tightJ.excess = 1909/100000/2^127 := rfl
theorem exK : tightK.excess = 2527/100000/2^127 := rfl
theorem exL : tightL.excess = 3879/100000/2^127 := rfl
theorem exM : tightM.excess = 6309/100000/2^127 := rfl
theorem exN : tightN.excess = 10370/100000/2^127 := rfl
theorem exO : tightO.excess = 15505/100000/2^127 := rfl

theorem ne_H_G : tightH ≠ tightG := ne_of_ex exH exG (by norm_num)
theorem ne_I_G : tightI ≠ tightG := ne_of_ex exI exG (by norm_num)
theorem ne_I_H : tightI ≠ tightH := ne_of_ex exI exH (by norm_num)
theorem ne_J_G : tightJ ≠ tightG := ne_of_ex exJ exG (by norm_num)
theorem ne_J_H : tightJ ≠ tightH := ne_of_ex exJ exH (by norm_num)
theorem ne_J_I : tightJ ≠ tightI := ne_of_ex exJ exI (by norm_num)
theorem ne_K_G : tightK ≠ tightG := ne_of_ex exK exG (by norm_num)
theorem ne_K_H : tightK ≠ tightH := ne_of_ex exK exH (by norm_num)
theorem ne_K_I : tightK ≠ tightI := ne_of_ex exK exI (by norm_num)
theorem ne_K_J : tightK ≠ tightJ := ne_of_ex exK exJ (by norm_num)
theorem ne_L_G : tightL ≠ tightG := ne_of_ex exL exG (by norm_num)
theorem ne_L_H : tightL ≠ tightH := ne_of_ex exL exH (by norm_num)
theorem ne_L_I : tightL ≠ tightI := ne_of_ex exL exI (by norm_num)
theorem ne_L_J : tightL ≠ tightJ := ne_of_ex exL exJ (by norm_num)
theorem ne_L_K : tightL ≠ tightK := ne_of_ex exL exK (by norm_num)
theorem ne_M_G : tightM ≠ tightG := ne_of_ex exM exG (by norm_num)
theorem ne_M_H : tightM ≠ tightH := ne_of_ex exM exH (by norm_num)
theorem ne_M_I : tightM ≠ tightI := ne_of_ex exM exI (by norm_num)
theorem ne_M_J : tightM ≠ tightJ := ne_of_ex exM exJ (by norm_num)
theorem ne_M_K : tightM ≠ tightK := ne_of_ex exM exK (by norm_num)
theorem ne_N_G : tightN ≠ tightG := ne_of_ex exN exG (by norm_num)
theorem ne_N_H : tightN ≠ tightH := ne_of_ex exN exH (by norm_num)
theorem ne_N_I : tightN ≠ tightI := ne_of_ex exN exI (by norm_num)
theorem ne_N_J : tightN ≠ tightJ := ne_of_ex exN exJ (by norm_num)
theorem ne_N_K : tightN ≠ tightK := ne_of_ex exN exK (by norm_num)
theorem ne_O_G : tightO ≠ tightG := ne_of_ex exO exG (by norm_num)
theorem ne_O_H : tightO ≠ tightH := ne_of_ex exO exH (by norm_num)
theorem ne_O_I : tightO ≠ tightI := ne_of_ex exO exI (by norm_num)
theorem ne_O_J : tightO ≠ tightJ := ne_of_ex exO exJ (by norm_num)
theorem ne_O_K : tightO ≠ tightK := ne_of_ex exO exK (by norm_num)

def Dpt (w : Row) : ℚ :=
  @ite ℚ (w = tightG) (Classical.propDecidable _) (953/1000)
    (@ite ℚ (w = tightH) (Classical.propDecidable _) (95/100)
      (@ite ℚ (w = tightI) (Classical.propDecidable _) (956/1000)
        (@ite ℚ (w = tightJ) (Classical.propDecidable _) (973/1000)
          (@ite ℚ (w = tightK) (Classical.propDecidable _) (944/1000) cutoff5713))))

theorem Dpt_G : Dpt tightG = 953/1000 := by
  unfold Dpt
  rw [@if_pos (tightG = tightG) (Classical.propDecidable _) rfl]

theorem Dpt_H : Dpt tightH = 95/100 := by
  unfold Dpt
  rw [@if_neg (tightH = tightG) (Classical.propDecidable _) ne_H_G, @if_pos (tightH = tightH) (Classical.propDecidable _) rfl]

theorem Dpt_I : Dpt tightI = 956/1000 := by
  unfold Dpt
  rw [@if_neg (tightI = tightG) (Classical.propDecidable _) ne_I_G, @if_neg (tightI = tightH) (Classical.propDecidable _) ne_I_H, @if_pos (tightI = tightI) (Classical.propDecidable _) rfl]

theorem Dpt_J : Dpt tightJ = 973/1000 := by
  unfold Dpt
  rw [@if_neg (tightJ = tightG) (Classical.propDecidable _) ne_J_G, @if_neg (tightJ = tightH) (Classical.propDecidable _) ne_J_H, @if_neg (tightJ = tightI) (Classical.propDecidable _) ne_J_I, @if_pos (tightJ = tightJ) (Classical.propDecidable _) rfl]

theorem Dpt_K : Dpt tightK = 944/1000 := by
  unfold Dpt
  rw [@if_neg (tightK = tightG) (Classical.propDecidable _) ne_K_G, @if_neg (tightK = tightH) (Classical.propDecidable _) ne_K_H, @if_neg (tightK = tightI) (Classical.propDecidable _) ne_K_I, @if_neg (tightK = tightJ) (Classical.propDecidable _) ne_K_J, @if_pos (tightK = tightK) (Classical.propDecidable _) rfl]

theorem Dpt_L : Dpt tightL = cutoff5713 := by
  unfold Dpt
  rw [@if_neg (tightL = tightG) (Classical.propDecidable _) ne_L_G, @if_neg (tightL = tightH) (Classical.propDecidable _) ne_L_H, @if_neg (tightL = tightI) (Classical.propDecidable _) ne_L_I, @if_neg (tightL = tightJ) (Classical.propDecidable _) ne_L_J, @if_neg (tightL = tightK) (Classical.propDecidable _) ne_L_K]

theorem Dpt_M : Dpt tightM = cutoff5713 := by
  unfold Dpt
  rw [@if_neg (tightM = tightG) (Classical.propDecidable _) ne_M_G, @if_neg (tightM = tightH) (Classical.propDecidable _) ne_M_H, @if_neg (tightM = tightI) (Classical.propDecidable _) ne_M_I, @if_neg (tightM = tightJ) (Classical.propDecidable _) ne_M_J, @if_neg (tightM = tightK) (Classical.propDecidable _) ne_M_K]

theorem Dpt_N : Dpt tightN = cutoff5713 := by
  unfold Dpt
  rw [@if_neg (tightN = tightG) (Classical.propDecidable _) ne_N_G, @if_neg (tightN = tightH) (Classical.propDecidable _) ne_N_H, @if_neg (tightN = tightI) (Classical.propDecidable _) ne_N_I, @if_neg (tightN = tightJ) (Classical.propDecidable _) ne_N_J, @if_neg (tightN = tightK) (Classical.propDecidable _) ne_N_K]

theorem Dpt_O : Dpt tightO = cutoff5713 := by
  unfold Dpt
  rw [@if_neg (tightO = tightG) (Classical.propDecidable _) ne_O_G, @if_neg (tightO = tightH) (Classical.propDecidable _) ne_O_H, @if_neg (tightO = tightI) (Classical.propDecidable _) ne_O_I, @if_neg (tightO = tightJ) (Classical.propDecidable _) ne_O_J, @if_neg (tightO = tightK) (Classical.propDecidable _) ne_O_K]

def Fpt (_ : Row) : ℚ := 28/100

theorem Fpt_eq (w : Row) : Fpt w = 28/100 := rfl

theorem cutoff5713_val : cutoff5713 = 5713/4002 * (78/100) := rfl

theorem Dpt_pos_G : 0 < Dpt tightG := by rw [Dpt_G]; norm_num
theorem Dpt_le_G : Dpt tightG ≤ cutoff5713 := by rw [Dpt_G, cutoff5713_val]; norm_num
theorem Dpt_pos_H : 0 < Dpt tightH := by rw [Dpt_H]; norm_num
theorem Dpt_le_H : Dpt tightH ≤ cutoff5713 := by rw [Dpt_H, cutoff5713_val]; norm_num
theorem Dpt_pos_I : 0 < Dpt tightI := by rw [Dpt_I]; norm_num
theorem Dpt_le_I : Dpt tightI ≤ cutoff5713 := by rw [Dpt_I, cutoff5713_val]; norm_num
theorem Dpt_pos_J : 0 < Dpt tightJ := by rw [Dpt_J]; norm_num
theorem Dpt_le_J : Dpt tightJ ≤ cutoff5713 := by rw [Dpt_J, cutoff5713_val]; norm_num
theorem Dpt_pos_K : 0 < Dpt tightK := by rw [Dpt_K]; norm_num
theorem Dpt_le_K : Dpt tightK ≤ cutoff5713 := by rw [Dpt_K, cutoff5713_val]; norm_num
theorem Dpt_pos_L : 0 < Dpt tightL := by rw [Dpt_L, cutoff5713_val]; norm_num
theorem Dpt_le_L : Dpt tightL ≤ cutoff5713 := by rw [Dpt_L]
theorem Dpt_pos_M : 0 < Dpt tightM := by rw [Dpt_M, cutoff5713_val]; norm_num
theorem Dpt_le_M : Dpt tightM ≤ cutoff5713 := by rw [Dpt_M]
theorem Dpt_pos_N : 0 < Dpt tightN := by rw [Dpt_N, cutoff5713_val]; norm_num
theorem Dpt_le_N : Dpt tightN ≤ cutoff5713 := by rw [Dpt_N]
theorem Dpt_pos_O : 0 < Dpt tightO := by rw [Dpt_O, cutoff5713_val]; norm_num
theorem Dpt_le_O : Dpt tightO ≤ cutoff5713 := by rw [Dpt_O]

theorem validAtOff_point2752 :
    Alias29.Draw2754P.FundedOff.ValidAtOff point2752 Dpt Fpt 19573 21423 1850 40000 := by
  intro w r h
  simp only [AllRows.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ 
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_G, Fpt_eq]; exact rowOk_G)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_H, Fpt_eq]; exact rowOk_H)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_I, Fpt_eq]; exact rowOk_I)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_J, Fpt_eq]; exact rowOk_J)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_K, Fpt_eq]; exact rowOk_K)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_L, Fpt_eq]; exact rowOk_L)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_M, Fpt_eq]; exact rowOk_M)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_N, Fpt_eq]; exact rowOk_N)
  · exact valid_of_rowOk Dpt Fpt _ _ (by rw [Dpt_O, Fpt_eq]; exact rowOk_O)

#print axioms rowOk_K
#print axioms ne_of_ex
#print axioms Fpt_eq
#print axioms validAtOff_point2752
#print axioms Dpt_G
#print axioms Dpt_H
#print axioms Dpt_I
#print axioms Dpt_J
#print axioms Dpt_K
#print axioms Dpt_L
#print axioms Dpt_M
#print axioms Dpt_N
#print axioms Dpt_O
#print axioms Dpt_pos_G
#print axioms Dpt_pos_H
#print axioms Dpt_pos_I
#print axioms Dpt_pos_J
#print axioms Dpt_pos_K
#print axioms Dpt_pos_L
#print axioms Dpt_pos_M
#print axioms Dpt_pos_N
#print axioms Dpt_pos_O
#print axioms Dpt_le_G
#print axioms Dpt_le_H
#print axioms Dpt_le_I
#print axioms Dpt_le_J
#print axioms Dpt_le_K
#print axioms Dpt_le_L
#print axioms Dpt_le_M
#print axioms Dpt_le_N
#print axioms Dpt_le_O
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
