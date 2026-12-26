import Uniform2752FinalPOuterTierP
import Uniform2754TransportBottomDriverOuterWired

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-line twin of `Fresh.wired`, `encoded`, `actualScenes`, `originalScenes`, `supply_eq` (Uniform2754TransportBottomDriverOuterWired, on main) for `BasisP P`:
`wiredP p fib := {p with source := fun d y S => patch (p.source d y S) fib}`, `encodedP P p f e := decoderP P (p e).value f`, `originalScenesP p e := (p e).scene f`, `actualScenesP p j := (wiredP (p j.1) j.2).scene f`, and
`supply_eqP (h : usable f) e : (originalScenesP p e).dist = decodeLaw (encodedP p e)` (a rewrite on `BasisP.scene`, both for `strong f` and for not strong, usable).
Adapted from `Uniform2754TransportBottomDriverOuterWired`; changes: `Basis` -> `BasisP P`, `decoder` -> `decoderP P`, `Basis.scene` -> `BasisP.scene`.
Open inputs: none. Joint satisfiability: `usable f` only.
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
set_option backward.isDefEq.respectTransparency false
open Stopped.Reader
open Physical

variable {E : Type} (P : _root_.Alias29.U2754.DigestP.Point)
def wiredP (p : BasisP P) (fib : FibTab) : BasisP P :=
  {p with source := fun d y S => patch (p.source d y S) fib}
variable (p : E → BasisP P) {f : Failures} (h : usable f)
def encodedP (e : E) := decoderP P (p e).value f
def actualScenesP (j : E × FibTab) := (wiredP P (p j.1) j.2).scene f
def originalScenesP (e : E) := (p e).scene f
include h in
theorem supply_eqP (e : E) :
    (originalScenesP P (f:=f) p e).dist = decodeLaw (encodedP P (f:=f) p e) := by
  by_cases hs : strong f
  · simp only [originalScenesP,BasisP.scene,dif_pos hs,encodedP]
  simp only [originalScenesP,BasisP.scene,dif_neg hs,dif_pos h,encodedP]
#print axioms supply_eqP

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
