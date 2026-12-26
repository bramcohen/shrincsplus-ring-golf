import Uniform2752FinalPOuterWiredP
import Uniform2754TransportBottomDriverOuterPhysicalKept
import Uniform2754TransportBottomDriverOuterPhysicalAccount

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-line twin of `Fresh.Kept.book`, `budgetFees`, `winsAt`, `expected_charge`, `expected_fee`, `raw_fit`, `side_fit`, `Environment`, `account`
(Uniform2754TransportBottomDriverOuterPhysicalKept, on main) for `p : E → BasisP P`; all names get the suffix `P`.
The scene of the book is `(p e.1).scene f` (`BasisP.scene`); the encoded law is `encodedP`; `supply_eqP` replaces `supply_eq`.
One change of statement: the retry bound is a HYPOTHESIS, not derived from the carry. `EnvironmentP` has the fields of `Environment` (`g nf rawLaw cover`) and, in place of `other pos rest due`, the single field
`retry : billed ξ (encodedP P p) (originalScenesP P p) (fun i => feeMean Q (budgetFeesP P p f v a i)) ≤ retryShare Q b`
(the expected fee of the retained records is at most `(Q-2)/2^272 + b`; its status is (c): the 2754 proof is `ready_rows` through `Player.player_price`/`Once.one_bound`, which take the 2754 carry).
`side_fitP (retry) : (bookP ..).actual (outerLawP ..) ≤ retryShare Q b` and
`accountP (env : EnvironmentP ..) : amount ≤ ENNReal.ofReal ((bookP ..).audit.amount (outerLawP ..)) + raw ∧ (bookP ..).actual (outerLawP ..) ≤ retryShare Q b`.
Adapted from `Uniform2754TransportBottomDriverOuterPhysicalKept`; changes: `Basis` -> `BasisP P`, `encoded/originalScenes/supply_eq` -> `encodedP/originalScenesP/supply_eqP`, `outerLaw` -> `outerLawP`,
`side_fit` uses the hypothesis `retry` in place of `ready_rows` (so no `directDebit`, `other`, `rest`, `due`).
Open inputs: `g nf rawLaw cover retry`. Joint satisfiability: `retry` is implied by the 2754 `rest`/`due` data whenever those exist; the other fields are those of the landed `Environment`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
namespace Kept
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {E : Type} [Fintype E] (ξ : Law E) (P : _root_.Alias29.U2754.DigestP.Point)
variable {Q : ℕ} (p : E → BasisP P) (f : Failures) (v : E → Dispatch Q)
variable (a : ∀ e r H, (plan v e).Retained ((p e.1).scene f).game r H)

def bookP : Family (E × FibTab) Q where
  x e := (plan v e).applyAt
  game e := ((p e.1).scene f).game
  ans e := ((p e.1).scene f).dist
  same e := ((p e.1).scene f).law
  quiet e := ((p e.1).scene f).quiet
  trial e r H := (plan v e).trial _ r H ((plan v e).keptRecord _ r H (a e r H))
  trigger e U r H L perm d := Network.tagged ((plan v e).applyAt U) Q _ r H U d L perm

def outerLawP := fibLaw ξ (encodedP P (f:=f) p)
def budgetFeesP (i : InputAt (E × FibTab)) := (a i.1 i.2.1 i.2.2).fee
def winsAtP (i : InputAt (E × FibTab)) := (plan v i.1).keptReward _ _ _ (a i.1 i.2.1 i.2.2)
theorem expected_chargeP :
    (bookP P p f v a).audit.amount (outerLawP ξ P p f) =
      billed ξ (encodedP P (f:=f) p) (originalScenesP P (f:=f) p) (winsAtP P p f v a) := rfl
theorem expected_feeP :
    (bookP P p f v a).audit.fee (outerLawP ξ P p f) =
      billed ξ (encodedP P (f:=f) p) (originalScenesP P (f:=f) p) (fun i => feeMean Q (budgetFeesP P p f v a i)) := rfl
#print axioms expected_feeP
#print axioms expected_chargeP

variable (h : usable f)
include h in
theorem raw_fitP (g : E → Starts → Table → Rows → ℚ) (nf : ∀ e r T u, 0 ≤ g e r T u)
    (cover : ∀ e r T, ∀ fib ∈ support (SF (encodedP P (f:=f) p e)), ∀ H ∈ support (ST (encodedP P (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAtP P p f v a ((e,fib),r,H) T) :
    rawAverage ξ (originalScenesP P (f:=f) p) g ≤ ENNReal.ofReal ((bookP P p f v a).audit.amount (outerLawP ξ P p f):ℝ) := by
  rw [expected_chargeP]
  refine charge_raw ξ _ _ (supply_eqP P p h) g nf _ ?_ cover
  intro i U
  unfold winsAtP Dispatch.keptReward _root_.Uniform2754.Compiler.Tape.flag
  split <;> decide
theorem side_fitP (b : ℚ)
    (retry : billed ξ (encodedP P (f:=f) p) (originalScenesP P (f:=f) p)
      (fun i => feeMean Q (budgetFeesP P p f v a i)) ≤ retryShare Q b) :
    (bookP P p f v a).actual (outerLawP ξ P p f) ≤ retryShare Q b := by
  refine ((bookP P p f v a).no_increase (outerLawP ξ P p f) (fun e r H => (a e r H).nn)).trans ?_
  rw [expected_feeP]
  exact retry
#print axioms raw_fitP
#print axioms side_fitP

structure EnvironmentP (amount raw : ℝ≥0∞) (b : ℚ) (h : usable f) where
  g : E → Starts → Table → Rows → ℚ
  nf : ∀ e r T u, 0 ≤ g e r T u
  rawLaw : amount ≤ rawAverage ξ (originalScenesP P (f:=f) p) g + raw
  cover : ∀ e r T, ∀ fib ∈ support (SF (encodedP P (f:=f) p e)), ∀ H ∈ support (ST (encodedP P (f:=f) p e)),
      g e r T (combined fib H) ≤ winsAtP P p f v a ((e,fib),r,H) T
  retry : billed ξ (encodedP P (f:=f) p) (originalScenesP P (f:=f) p)
      (fun i => feeMean Q (budgetFeesP P p f v a i)) ≤ retryShare Q b
theorem accountP {amount raw : ℝ≥0∞} {b : ℚ} {h : usable f} (env : EnvironmentP ξ P p f v a amount raw b h) :
    amount ≤ ENNReal.ofReal ((bookP P p f v a).audit.amount (outerLawP ξ P p f):ℝ) + raw ∧
    (bookP P p f v a).actual (outerLawP ξ P p f) ≤ retryShare Q b := by
  exact ⟨env.rawLaw.trans (add_le_add (raw_fitP ξ P p f v a h env.g env.nf env.cover) le_rfl),
    side_fitP ξ P p f v a b env.retry⟩
#print axioms accountP

end Kept
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
