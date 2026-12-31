import Uniform2754OutsideTripleProbeSeries
import Uniform2754OutsideTripleDepleteProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

set_option maxHeartbeats 30000000
def denseRow (b : ℕ) : ℕ := (eval% (OutsideProbeSeries.table true false [])).getD b 0

def denseFee (b p : ℕ) : ℕ :=
  if b < 40 then (denseRow b >>> (49*p)) % 562949953421312 else scale

def eligible (p : ℕ) (e : Token) := p=0 ∨ ¬DenseHits (p-1) e
instance (p : ℕ) (e : Token) : Decidable (eligible p e) := by unfold eligible; infer_instance

def denseDue (b p : ℕ) (e : Token) : ℕ :=
  if eligible p e then denseFee (denseJump e) (b+1) else 0

def relevant (b : ℕ) := tokens.filter fun e => decide (DenseHits b e)

def denseStep (b p : ℕ) : Prop :=
  denseFee b p = scale ∨
    30 * ((relevant b).map (denseDue b p)).sum ≤ 2048 * denseFee b p
instance (b p : ℕ) : Decidable (denseStep b p) := by unfold denseStep; infer_instance

theorem denseTable : ∀ b : Fin 40, ∀ p : Fin 40, denseStep b.val p.val := by decide +kernel
theorem denseInitial : 64 * denseFee 0 0 ≤ scale := by decide +kernel
#print axioms denseTable
#print axioms denseInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
