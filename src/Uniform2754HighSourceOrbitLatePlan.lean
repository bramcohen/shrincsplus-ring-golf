import Uniform2754HighSourceOrbitLateLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false
variable {I : Type} [Fintype I] [DecidableEq I] (p : I → Ticket → Path) (H : I → Ticket → Prop)
abbrev LateSlot := {v : Slot // 19≤v.t ∧ v.t≤44}
def chargeLate (T : Finset I) (v : I → LateSlot) (i : I) (x : Ticket) :=
    if i∈T then Masks.ind (H i x ∧ (p i x).site (v i).val.t=(v i).val.u)
    else Masks.ind (H i x)
def poolMask (b : I → Ticket) := ∏ i,Masks.ind (H i (b i))
abbrev LatePlan (I : Type) (d : ℕ) := Finset I → Fin d.factorial → I → LateSlot
def lateSum (pool : Finset I) (d : ℕ) (v : LatePlan I d) (b : I → Ticket) :=
 ∑ T ∈ pool.powersetCard d,∑ l : Fin d.factorial,∏ i,chargeLate p H T (v T l) i (b i)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
