import Uniform2754OutsideTripleProbeSeries
import Uniform2754OutsideTripleDepleteWholeProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

set_option maxHeartbeats 35000000

def short : List Token :=
  (List.range 7).flatMap fun i => (List.range (2^i+1)).map fun x => (i,x)
def mult (e : Token) : ℕ := if e.1=6 then 15 else 1
def row (b : ℕ) : ℕ := (eval% (OutsideProbeSeries.table false true [])).getD b 0

def fee (b p : ℕ) : ℕ :=
  if b < 62 then (row b >>> (49*p)) % 562949953421312 else scale

def wholeDue (b p : ℕ) (e : Token) : ℕ :=
  if p=0 ∨ ¬WholeHits (p-1) e then mult e * fee (wholeJump e) (b+1) else 0

def wholeRelevant (b : ℕ) := short.filter fun e => decide (WholeHits b e)

def wholeStep (b p : ℕ) : Prop :=
  fee b p = scale ∨
    28 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2047 * fee b p
instance (b p : ℕ) : Decidable (wholeStep b p) := by unfold wholeStep; infer_instance

theorem wholeTable : ∀ b : Fin 62, ∀ p : Fin 62, wholeStep b.val p.val := by decide +kernel
theorem wholeInitial : 3700 * fee 0 0 ≤ scale := by decide +kernel
#print axioms wholeTable
#print axioms wholeInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Future
