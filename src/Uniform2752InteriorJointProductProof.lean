import Uniform2752InteriorJointFibrePaid
import Uniform2752InteriorJointFloor
import Uniform2752InteriorJointPinned
import Uniform2752InteriorJointDark
import Uniform2752InteriorJointLedger

/-! JointProductProof2752. End-to-end wiring `M9 -> M10 -> M11 -> M12`:
discharges `LedgerProof.dark` (via `noDark`) and `LedgerProof.product`
(via `columnBoundOfStaged` + `pinnedTotalBound` + `pinnedTests_iff` + `quoteFloor`)
with ONLY `M8`'s staged total (`FibreStagedModel.stagedTotal`) left open. -/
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

/-- End-to-end `M9 -> M10 -> M11 -> M12` discharge of `LedgerProof.dark` and
`LedgerProof.product` for `ledgerSource k q lo hi pick u`:
takes ONLY per-fiber `FibreStagedModel` (`M8`'s staged total) and the outer-fiber
budget sum `∑ v, (F v).common * (F v).cap ≤ (l.rate ... / 2048)^o.1.val * ∏ i, rowPrice`. -/
theorem darkAndProductOfStaged (l : Ledger) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Trace11 → ℕ) (u : Trace11) (w : Weight)
    (gpos : ∀ f, 0 < l.rate f)
    (nn : ∀ i, 0 ≤ rowPrice k q u l.rate w i)
    (staged : ∀ I ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
      let o := repAt (finalState u).2.2.1.val d
      Viable (finalState u).2.2.1.val o →
      ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
        ∃ F : ∀ v : OuterKey k, FibreStagedModel k lo hi (menuAt q (pick u)) c u (I, o) t v,
          (∑ v : OuterKey k, (F v).common * (F v).cap) ≤
            (l.rate (finalState u).2.1.val / 2048) ^ o.1.val *
              ∏ i, rowPrice k q u l.rate w i) :
    DarkOK (ledgerSource k q lo hi pick u) c u l.rate ∧
      floorPrice (ledgerSource k q lo hi pick u) c u l.rate ≤
        ∏ i, rowPrice k q u l.rate w i := by
  refine ⟨darkOfPos (ledgerSource k q lo hi pick u) c u l.rate gpos,
    productOfPinned l.pos ⟨nn, fun I hiI d hv => ?_⟩⟩
  let o := repAt (finalState u).2.2.1.val d
  have hcol : ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
      (∑ f, startMean k I (forcedDraw (ledgerSource k q lo hi pick u) c u (I, o) t f)) ≤
        (l.rate (finalState u).2.1.val / 2048) ^ o.1.val * ∏ i, rowPrice k q u l.rate w i := by
    intro t ht
    obtain ⟨F, hsum⟩ := staged I hiI d hv t ht
    exact (columnBoundOfStaged F).trans hsum
  have hpin := pinnedTotalBound (ledgerSource k q lo hi pick u) c u I o
    ((l.rate (finalState u).2.1.val / 2048) ^ o.1.val * ∏ i, rowPrice k q u l.rate w i) hcol
  simpa only [mul_assoc] using hpin

#print axioms darkOfPos
#print axioms productOfPinned
#print axioms darkAndProductOfStaged
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
