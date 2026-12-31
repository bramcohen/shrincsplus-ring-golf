import Uniform2754OutsideTripleProbeSeries
import Uniform2754OutsideTripleDepleteNear
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

set_option maxHeartbeats 100000000
def omitRow (b : ℕ) : ℕ := (eval% (OutsideProbeSeries.layers 5 [])).getD b 0

def omitFee (m b p : ℕ) : ℕ :=
  if b < 40 then (omitRow (m*40+b) >>> (49*p)) % 562949953421312 else scale

def omitDue (m b p : ℕ) (e : Token) : ℕ :=
  if eligible p e then omitFee m (denseJump e) (b+1) else 0

def omitStep (m b p : ℕ) : Prop :=
  p > b ∨ omitFee (m+1) b p = scale ∨
  (omitFee m (b+4) p ≤ omitFee (m+1) b p ∧
    30 * ((relevant b).map (omitDue (m+1) b p)).sum ≤ 2048 * omitFee (m+1) b p)
instance (m b p : ℕ) : Decidable (omitStep m b p) := by unfold omitStep; infer_instance

theorem omitBase : ∀ b : Fin 40, ∀ p : Fin 40, p.val > b.val ∨ omitFee 0 b.val p.val = scale ∨
    30 * ((relevant b.val).map (omitDue 0 b.val p.val)).sum ≤ 2048 * omitFee 0 b.val p.val :=
  by decide +kernel

theorem omitTable : ∀ m : Fin 4, ∀ b : Fin 40, ∀ p : Fin 40,
    omitStep m.val b.val p.val := by decide +kernel
theorem omitInitial : ∀ m : Fin 5, 2 ≤ m.val →
    64 * omitFee m.val 0 0 ≤ m.val * scale := by decide +kernel
#print axioms omitBase
#print axioms omitTable
#print axioms omitInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
