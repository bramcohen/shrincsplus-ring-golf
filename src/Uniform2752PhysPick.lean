import Uniform2752DigestRates
import Uniform2752PhysKind
import Uniform2754CallsWidth

/-! The redesign's deterministic decision for one digest and failure history.
`Uniform2752PhysSelect` proves the selector's probability bounds separately. -/
set_option autoImplicit false
namespace Uniform2752.PhysSelect
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage width)
open Uniform2752.PhysPlan (Kind)
open scoped Classical
noncomputable section

/-- The address of a place at a failure stage. -/
def addrEq : Stage → Place → Place → Prop
  | .third, s, t => s.2.2.2 = t.2.2.2
  | .second, s, t => s.2.2 = t.2.2
  | .first, s, t => s.2 = t.2
  | .owner, s, t => s = t

/-- **The exact exclusion**: an earlier failure at the same address of its failing stage. -/
def excluded (fs : History Place) (s : Place) : Prop := ∃ f ∈ fs, addrEq f.2 s f.1

/-- The stratum: how many leading HT stages an earlier record shares. -/
def stratum (fs : History Place) (s : Place) : Option ℕ :=
  if ∃ f ∈ fs, s.2 = f.1.2 then some 0
  else if ∃ f ∈ fs, s.2.2 = f.1.2.2 then some 1
  else if ∃ f ∈ fs, s.2.2.2 = f.1.2.2.2 then some 2
  else none

def kindOf (fs : History Place) (s : Place) : Kind :=
  if excluded fs s then .skip else
    match stratum fs s with
    | none => .fresh (width s)
    | some i => .shared i (width s)

/-- **What one digest does** under the redesign's selector. -/
def kind (mark : Mark) (fs : History Place) (a : BitVec 256) : Kind :=
  match pick mark a with
  | none => .skip
  | some s => kindOf fs s

end
end Uniform2752.PhysSelect
