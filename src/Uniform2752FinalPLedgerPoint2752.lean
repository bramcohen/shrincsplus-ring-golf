import Uniform2752FinalPPinnedBounds
import Alias29ContactsLedger

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), adapted from `Alias29ContactsLedger.assemble` (same fields `pool`, `hd`, `mean`, `reg`, `hc`,
`nx := lowPos`, `ny := abovePos`, `localPrice := (rangeCover ..).le`), with the three scaled pinned bounds of
`Uniform2752FinalPPinnedBounds` (`mean_point2752`, `regular_point2752`, `high_point2752`) as input instead of the unscaled table bounds.

Why the ledger is unscaled: `External.Ledger actualLaw largeLaw a d` speaks about `g.sumFee`, `c.pooledCost` and the literals
`22400`, `3200`, `40000/10^6`, `External.reserve = 1/10^6`, `2/10^16`; none depends on the scan point. The scan point enters only
through the pinned totals, which carry the factor `Draw2754P.ratio point2752 = 5713/4002`. Since that ratio is at least 1
(`ratio_point2752_one_le`) and the fees are non-negative, `S ≤ ratio * S`, so a bound on the scaled total gives the bound on the
unscaled one.

Theorems: `ratio_point2752_one_le` (`1 ≤ ratio point2752`, unfolding `ratio P = P.K/4002` and `point2752_K`).
`commonPrice_nonneg`, `common_nonneg`, `sumFee_nonneg`, `pooledCost_nonneg` are proved here, from `Load.directNN`, `Load.linearNN`,
`Law.pos`, `Charges.nn` and the definitions of `common` (a cast natural over `2^200`) and `commonPrice`; with them the three
non-negativity hypotheses are not needed and are dropped. `ledger_point2752` builds the ledger.

The extra `+1` in `a+1` is `External.reserve = 1/10^6`: the pinned `reg` is `ratio * directTotal + R ≤ a/10^6` with a free
`R ≥ 0`, and the ledger needs `directTotal + 1/10^6 ≤ (a+1)/10^6`, which follows from `directTotal ≤ a/10^6`.
Plug-in: the output `External.Ledger actualLaw largeLaw (a+1) dd` is the input `Lg` of `witnessed_scanOffAPinned5713` with
`aL := a+1`, `dL := dd`, where `a`, `dd` are the same as in its `total` and `hd` hypotheses (`total : a+dd ≤ 21423`,
`hd : dd ≤ 1850`; these give `pool` `(a+1)+dd ≤ 21424 ≤ 22400` and `hd` `dd ≤ 1850 ≤ 3200`).

Constants: `ratio point2752` is the only function of the scan point. The pool bounds `21423`, `1850` are the literals of the
pinned top; `22400`, `3200`, `40000/10^6`, `2/10^16` are the ledger literals.

Named hypotheses and 5713 status: `R0 : 0 ≤ R` (a) (the free slack of the direct bound, `R := reserve` style, supplied by the
caller); `total`, `hd` (a) (the pool of the pinned top); `mean`, `reg`, `high` (c) (the three scaled table totals, the open
numeric inputs; they are exactly the conclusions of `mean_point2752`, `regular_point2752`, `high_point2752`, so they are
discharged by those lemmas once the candidate totals `hm`, `hr`, `hh` are supplied). Nothing else is assumed.
Joint satisfiability: `mean`, `reg`, `high` are inequalities between non-negative totals and chosen `a`, `dd`, so for `a`, `dd`
large enough within `total` and `hd` (and `R = 0`) they hold exactly when the candidate totals are small enough; the witness is
not vacuous, but their truth is the open status (c) input. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open scoped Classical
noncomputable section

theorem ratio_point2752_one_le : 1 ≤ Draw2754P.ratio point2752 := by
  unfold Draw2754P.ratio
  rw [point2752_K]
  norm_num

theorem common_nonneg (k j : ℕ) : 0 ≤ Load.common k j := by
  unfold Load.common
  positivity

theorem commonPrice_nonneg (t : Fin 3) (j : Fin 28) : 0 ≤ Load.commonPrice t j := by
  unfold Load.commonPrice
  exact mul_nonneg (Nat.cast_nonneg _) (common_nonneg _ _)

theorem sumFee_nonneg {B : Type} [Fintype B] (g : Load.Grid B) (φ : Block → ℚ) (nn : ∀ p, 0 ≤ φ p) :
    0 ≤ g.sumFee φ :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (commonPrice_nonneg _ _) ((g.dist _ _).pos _)) (nn _)

theorem pooledCost_nonneg (c : Load.Charges) : 0 ≤ c.pooledCost := by
  unfold Load.Charges.pooledCost Load.unscaled
  exact Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (common_nonneg _ _) (c.nn t _))

theorem ledger_point2752 {a dd R : ℚ} (R0 : 0 ≤ R) (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    (mean : Draw2754P.ratio point2752 * actualGrid.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : Draw2754P.ratio point2752 * actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio point2752 * (actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6) :
    External.Ledger actualLaw largeLaw (a+1) dd := by
  have nl : 0 ≤ actualGrid.sumFee Load.linearFee := sumFee_nonneg _ _ Load.linearNN
  have nd : 0 ≤ actualGrid.sumFee Load.directFee := sumFee_nonneg _ _ Load.directNN
  have nh : 0 ≤ actualHeavy.pooledCost + 2/10^16 := by
    have := pooledCost_nonneg actualHeavy
    linarith
  have r1 := ratio_point2752_one_le
  have hl := le_mul_of_one_le_left nl r1
  have hdr := le_mul_of_one_le_left nd r1
  have hh := le_mul_of_one_le_left nh r1
  exact
  { pool := by linarith
    hd := by linarith
    mean := hl.trans mean
    reg := by unfold External.reserve; linarith
    hc := hh.trans high
    nx := lowPos
    ny := abovePos
    localPrice := fun k n b => (rangeCover k n b).le }

#print axioms ratio_point2752_one_le
#print axioms common_nonneg
#print axioms commonPrice_nonneg
#print axioms sumFee_nonneg
#print axioms pooledCost_nonneg
#print axioms ledger_point2752
end
end Short2755.Primary.RootGame.Alias29.Reentry
