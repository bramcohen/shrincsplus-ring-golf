import Uniform2752FinalPWindow2
import Uniform2752HeaderWindows
import Uniform2754FinalWindow
import Uniform2754HeaderValid
set_option autoImplicit false
/-! The bound of the parametric window at a scan point `P` in the interval: the twin of
`Window.bound`, with the ledger step replaced by the hypothesis `WindowLink.funded` (the sheet form of `funded2754`)
and the mean condition taken from `mean_ok`. The pooled term of `mean_ok` is dominated by
`Draw2752P.WindowSheet.available`, which adds the nonnegative `shift` term. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2752P
open Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Census Batch
open _root_.Alias29.U2754.Digest (Place)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)

/-- The sheet form of `funded2754`: the ledger step with `available` of the sheet `W`. -/
def Funded2752 (W : WindowSheet) : Prop :=
  ∀ {I : Type} [Fintype I] {q : ℕ} (a : Trial I q) (w : Row) (r : ℚ), (w,r) ∈ AllRows.rows → 380688 ≤ q →
    (w.lo ≤ q ∨ w = tightG) →
    a.tape.ev a.tape.mx ≤ Alt131.c + W.available w r / 2^127 →
    a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q * fee w →
    ∀ p : ℚ, p ≤ a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore) →
      loaded q p ≤ q * (1/2^127)

/-- How the window sheet `W` is tied to the scan sheet `S` at the point `P`; replaces the old `WindowBudget2.pool`,
`Draw2754.windowSchedule`, `funded2754` and `allowanceAt` of the 2,754 file. -/
structure WindowLink (S : ScanSheet) (P : _root_.Alias29.U2754.DigestP.Point) (W : WindowSheet) : Prop where
  cap_eq : W.cap = S.total
  heavy_eq : W.heavyCap = S.heavyCap
  ratio_eq : W.ratio = Draw2754P.ratio P
  ratio_pos : 0 < W.ratio
  rows : W.Rows
  funded : Funded2752 W
  /-- `ceilingIff` at the sheet allowance: `loaded q p ≤ q/2^127` gives `p ≤ W.allowance q` once `100 ≤ q` -/
  /-- The one remaining 2,754 tie: `mixed_horizon` and `Final2754P.weak_total`/`short_price` still speak of the
  2,754 `allowanceAt`; this equation goes away when they are parametrised by the sheet allowance. -/
  allow_eq : ∀ q : ℕ, Short2755.Primary.RootGame.CellChoice.Build.allowanceAt q = W.allowance q
  ceiling : ∀ (q : ℕ), 100 ≤ q → ∀ p : ℚ, loaded q p ≤ q * (1/2^127) → p ≤ W.allowance q

theorem pooled_eq {S : ScanSheet} {P : _root_.Alias29.U2754.DigestP.Point} {W : WindowSheet}
    (L : WindowLink S P W) (r : ℚ) : W.pooled r = Draw2754P.pooled S.total S.heavyCap r := by
  unfold WindowSheet.pooled Draw2754P.pooled
  rw [L.cap_eq, L.heavy_eq]

theorem pooled_le_available {S : ScanSheet} {P : _root_.Alias29.U2754.DigestP.Point} {W : WindowSheet}
    (L : WindowLink S P W) (w : Row) (r : ℚ) :
    Draw2754P.pooled S.total S.heavyCap r + Cap.F w * 2^127 ≤ W.available w r := by
  rw [← pooled_eq L r]
  exact Short2755.Primary.RootGame.Alias29.Draw2752P.WindowSheet.pooled_le_available L.ratio_pos w r

theorem Window.boundP {I K : Type} [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan S P) {L M B : ℚ}
    (b : WindowBudget2 S P L M B) (W : WindowSheet) (link : WindowLink S P W)
    (u : Window P I K q p) (low : 380688 ≤ q) :
    p ≤ W.allowance q := by
  have mean' : u.trial.tape.ev u.trial.tape.mx ≤
      Alt131.c + W.available u.row u.rate / 2^127 :=
    (mean_ok hK b u).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (pooled_le_available link u.row u.rate)
        (by norm_num : (0:ℚ) ≤ 2^127)))
  exact link.ceiling q (by omega) p
    (link.funded u.trial u.row u.rate u.entry low u.edge mean' u.early p u.pay)

#print axioms pooled_eq
#print axioms pooled_le_available
#print axioms Window.boundP
end
end Short2755.Primary.RootGame.Alias29.External.Final2752P
