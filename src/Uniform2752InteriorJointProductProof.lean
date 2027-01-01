import Uniform2752InteriorJointFibrePaid
import Uniform2752InteriorJointFloor
import Uniform2752InteriorJointPinned
import Uniform2752InteriorJointDark
import Uniform2752InteriorJointLedger

/-! JointProductProof2752. Discharges `LedgerProof.dark` (via `noDark`) and
`LedgerProof.product` (via `PinnedTests` ↔ `ScalarQuote` ↔ `quoteFloor`) for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Discharges `LedgerProof.dark` whenever guard rates are strictly positive. -/
theorem darkOfPos (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ)
    (pos : ∀ f, 0 < g f) : DarkOK S c u g :=
  noDark S c u g pos

/-- Discharges `LedgerProof.product` (`floorPrice ≤ ∏ i, rowPrice`) from `PinnedTests`. -/
theorem productOfPinned {S : Source k q} {c : Case} {u : Trace11} {g : ℕ → ℚ}
    {w : Weight} (hg : ∀ f, 0 ≤ g f) (hp : PinnedTests S c u g w) :
    floorPrice S c u g ≤ ∏ i, rowPrice k q u g w i := by
  have sq : ScalarQuote S c u g w := (pinnedTests_iff hg).mp hp
  have qf := (quoteFloor (S := S) (c := c) (u := u) (w := w) hg).mp
    ((scalar_iff (S := S) (c := c) (u := u) (w := w) hg).mp sq)
  exact qf.2.2

/-- Discharges `PinnedTests` from uniform per-accepted-column roster bounds
(via `M11`'s `pinnedTotalBound`). -/
theorem pinnedTestsOfColumns {S : Source k q} {c : Case} {u : Trace11} {g : ℕ → ℚ}
    {w : Weight}
    (nn : ∀ i, 0 ≤ rowPrice k q u g w i)
    (col : ∀ I ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
      let o := repAt (finalState u).2.2.1.val d
      Viable (finalState u).2.2.1.val o →
      ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
        (∑ f, startMean k I (forcedDraw S c u (I, o) t f)) ≤
          (g (finalState u).2.1.val / 2048) ^ o.1.val * ∏ i, rowPrice k q u g w i) :
    PinnedTests S c u g w := by
  refine ⟨nn, fun I hi d hv => ?_⟩
  let o := repAt (finalState u).2.2.1.val d
  have h := pinnedTotalBound S c u I o
    ((g (finalState u).2.1.val / 2048) ^ o.1.val * ∏ i, rowPrice k q u g w i)
    (col I hi d hv)
  simpa only [mul_assoc] using h

/-- End-to-end discharge of both `LedgerProof.dark` and `LedgerProof.product`
for a concrete `Ledger` from positive guard rates and per-accepted-column bounds. -/
theorem darkAndProductOfColumns (l : Ledger) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Trace11 → ℕ) (u : Trace11) (w : Weight)
    (gpos : ∀ f, 0 < l.rate f)
    (nn : ∀ i, 0 ≤ rowPrice k q u l.rate w i)
    (col : ∀ I ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
      let o := repAt (finalState u).2.2.1.val d
      Viable (finalState u).2.2.1.val o →
      ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
        (∑ f, startMean k I (forcedDraw (ledgerSource k q lo hi pick u) c u (I, o) t f)) ≤
          (l.rate (finalState u).2.1.val / 2048) ^ o.1.val * ∏ i, rowPrice k q u l.rate w i) :
    DarkOK (ledgerSource k q lo hi pick u) c u l.rate ∧
      floorPrice (ledgerSource k q lo hi pick u) c u l.rate ≤
        ∏ i, rowPrice k q u l.rate w i :=
  ⟨darkOfPos (ledgerSource k q lo hi pick u) c u l.rate gpos,
    productOfPinned l.pos (pinnedTestsOfColumns nn col)⟩

#print axioms darkOfPos
#print axioms productOfPinned
#print axioms pinnedTestsOfColumns
#print axioms darkAndProductOfColumns
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
