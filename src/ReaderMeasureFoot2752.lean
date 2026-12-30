import ReaderMeasureOwnerNeed2752
import ReaderMeasureNeed2752

/-! Compute the protected source coordinates directly from the calls.
ReaderMeasureSpace2752, Computing the common retained record. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 2600000
attribute [local irreducible] layoutDeep

structure Policy (D : Finset Query) where
  hb : Bank.book ⊆ D
  calls : Calls D
  retry : MachineState → ℕ → Prop
  entry : P → Fin (newCT 0) → MachineState
  extra : D → Prop

namespace Policy
variable {D : Finset Query} (a : Policy D) (x : D → Ans)

abbrev norm := Owner.normalized a.retry a.entry a.calls

def firstLayer (d : D) :=
  ∃ j : J_HT3 D, j.val = d ∧ (a.calls.ht3 (tau a.hb 3 0 x)).need (fun k => x k.val) j

def lastLayer (d : D) :=
  ∃ p, clearAt a.hb a.calls p x ∧
    Owner.need a.retry p (a.entry p (ownerCarry a.hb a.calls p x)) x d

def foot (d : D) :=
  a.extra d ∨ (∃ l n, l < 4 ∧ ∃ i j, endpoint a.hb l n i j = d) ∨
  a.firstLayer x d ∨ (top a.hb a.calls).need a.hb a.calls.ht2 x d ∨
  (suffix a.hb a.calls).need a.hb a.calls.ht1 x d ∨
  (branch a.hb a.calls).need a.hb a.calls.ht0 x d ∨ a.lastLayer x d

theorem kept {K : D → Prop} (incl : ∀ d, a.foot x d → K d) :
    Kept a.hb a.calls a.retry a.entry K x where
  endpoints l n hl i j := incl _ (.inr (.inl ⟨l,n,hl,i,j,rfl⟩))
  ht3 := (a.calls.ht3 (tau a.hb 3 0 x)).keep_need (fun j => j.val) K x
    (fun j h => incl _ (.inr (.inr (.inl ⟨j,rfl,h⟩))))
  ht2 := (top a.hb a.calls).keep_need a.hb a.calls.ht2 x K
    (fun d h => incl d (.inr (.inr (.inr (.inl h)))))
  ht1 := (suffix a.hb a.calls).keep_need a.hb a.calls.ht1 x K
    (fun d h => incl d (.inr (.inr (.inr (.inr (.inl h))))))
  ht0 := (branch a.hb a.calls).keep_need a.hb a.calls.ht0 x K
    (fun d h => incl d (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  letters p on := Owner.keep_need a.retry p _ x K
    (fun d h => incl d (.inr (.inr (.inr (.inr (.inr (.inr ⟨p,on,h⟩)))))))

theorem replace (y : D → Ans) (same : ∀ d, a.foot x d → x d = y d) :
    Replacement a.hb a.norm x y :=
  Kept.replace a.hb a.calls a.retry a.entry (a.kept x (fun _ h => h)) same

#print axioms kept
#print axioms replace
end Policy
end
end Uniform2752.Reader.Prep.Measure
