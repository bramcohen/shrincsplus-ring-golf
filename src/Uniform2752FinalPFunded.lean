import Uniform2754HeaderPWindows
import Uniform2754HeaderValid

/-! Statement and proofs; built by the lead before landing.

Scan-point twin of `Funded.risk/x/v/costAt/valid` and `Prefix.funded2754` (Uniform2754HeaderValid.lean:11-52), for a scan
point `P : DigestP.Point` (`P.K = 29*P.h`) and parameters `cap heavy lin : ℚ` of `Draw2754P.available`.

* `Draw2754P.Funded.risk/x/v/costAt P cap heavy lin w r`: the old definitions with `Draw2754.available w r` replaced by
  `Draw2754P.available P cap heavy lin w r` (namespace `Draw2754P.Funded`, mirroring `Draw2754.Funded`).
* `Draw2754P.Funded.ValidAt P cap heavy lin`: a Prop, the NAMED HYPOTHESIS of everything downstream. It says that for each of
  the nine rows `(w,r) ∈ AllRows.rows` the exact conjunction concluded by the old `Funded.valid` holds with the P definitions.
  It is the nine-row numeric check on `available`, which depends on `K` through `cutoff P = ratio P * width`.
  At the 2,754 reference point (K = 4379, cap 22451, heavy 3200, lin 40000) it is the old `Funded.valid`
  (Uniform2754HeaderValid.lean:17). At the 2,752 point (K = 5713) it is a separate numeric check, stated in the companion file
  Uniform2752FinalPFundedPoint (`validAt_point2752`); whether it holds is an open numeric item.
* `CellChoice.PrefixP.funded2754 P cap heavy lin hv ...`: old `Prefix.funded2754` (Uniform2754HeaderValid.lean:30-52) with the
  mean hypothesis `a.tape.ev a.tape.mx ≤ Alt131.c + available P cap heavy lin w r/2^127`, and `Funded.valid w r h` replaced by
  `hv w r h`. The proof is the old one with `risk` unfolded at P. It lives in `CellChoice.PrefixP` (the P twin of
  `CellChoice.Prefix`).

Constants that became functions of `P`: `available P` (through `cutoff P`, `meanCap P`), hence `risk`, `x`, `v`, `costAt`.
Literals not functions of `K`: `380688`, `tier`, `2/2^160`, `1/2^127`, `5/3`-type constants inside `valid`, the nine rows,
`floorQ`, `Alt131.c`, `Primary.allowance`; the values `22451`, `3200`, `40000` are now the parameters `cap`, `heavy`, `lin`.

Named hypothesis: `hv : ValidAt P cap heavy lin` (not one of the acceptance-interval items 1 and 15; it is a numeric
row-table check). Joint satisfiability: `ValidAt P 22451 3200 40000` holds at K = 4379 by the old `Funded.valid`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.Funded
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
def risk (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
  Alt131.c + available P cap heavy lin w r/2^127 - floorQ
def x (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
  ((PrefixMean.start w).lo:ℚ)*risk P cap heavy lin w r*(1+2*risk P cap heavy lin w r)
def v (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
  floorQ+(1-l6 (x P cap heavy lin w r))/(PrefixMean.start w).lo
def costAt (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) (w : Row) (r : ℚ) := biasFactor *
  (tier*(v P cap heavy lin w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

def ValidAt (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) : Prop :=
  ∀ (w : Row) (r : ℚ), (w,r) ∈ AllRows.rows →
    0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
    0 ≤ risk P cap heavy lin w r ∧ risk P cap heavy lin w r ≤ 1/2 ∧
    x P cap heavy lin w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v P cap heavy lin w r ∧
    Primary.allowance*costAt P cap heavy lin w r ≤ 1/2^127
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.Funded

namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide
namespace PrefixP
open Prefix PrefixMean

open Gain
theorem funded2754 (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ)
    (hv : Alias29.Draw2754P.Funded.ValidAt P cap heavy lin)
    {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
    (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (low : 380688 ≤ q)
    (l : w.lo ≤ q ∨ w = tightG)
    (mean : a.tape.ev a.tape.mx ≤ Alt131.c +
      Alias29.Draw2754P.available P cap heavy lin w r/2^127)
    (he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*fee w)

    (p : ℚ) (pay : p ≤ a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) :
    loaded q p ≤ q*(1/2^127) := by
  obtain ⟨op,prior,nn,small,ar,wk,co⟩ := hv w r h
  have lo : (PrefixMean.start w).lo ≤ q := by
    rcases l with l|rfl
    · exact prior.trans l
    · exact low
  have st : a.tape.cost q ≤ q*Alias29.Draw2754P.Funded.v P cap heavy lin w r := by
    apply strongAt a.tape op lo _ nn small ar
    unfold Alias29.Draw2754P.Funded.risk
    rw [sub_add_cancel]
    exact mean

  have ht := mul_le_mul_of_nonneg_left st (by decide +kernel : 0 ≤ tier)
  refine ((increasing q) pay).trans ?_
  unfold loaded
  rw [show combined131 q (tier * (a.tape.cost q + a.tape.ev (terminalCost a.count.n w a.earlyScore)) +
         2/2^160) 0 =
       combined131 q (tier*a.tape.cost q+2/2^160) (a.tape.ev (terminalCost a.count.n w a.earlyScore))
       by unfold combined131; ring]
  calc
    _ ≤ Primary.allowance*(q*Alias29.Draw2754P.Funded.costAt P cap heavy lin w r) :=
      mul_le_mul_of_nonneg_left (composeAt op lo (add_le_add ht (le_refl (2/2^160))) he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*Alias29.Draw2754P.Funded.costAt P cap heavy lin w r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)
#print axioms funded2754
end PrefixP
end
end Short2755.Primary.RootGame.CellChoice
