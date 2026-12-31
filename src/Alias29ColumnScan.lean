import Alias29ColumnPublic
import Alias29HotSelect
import Alias29ReadWords
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
open _root_.Alias29.Images.Hot
open CellChoice.Build.KeyTail
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
abbrev Marks := Fin 108098 × Fin 108098
def target (v : Marks) : Carry :=
 fun p _ _ _ _ => if p.2.2.2.val < 256 then v.1 else v.2
def blocked (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) : Prop :=
 (read x).1.2.2 ∈ c ∨ (read x).1.2.2.2 ∈ d
instance (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :
 Decidable (blocked d c x) := by unfold blocked;infer_instance
variable (v : Marks) {f : Failures} (h : usable f)
def liveAt (f : Failures) (x : Answer) :=
 let p := (read x).1
 p ∉ f.leaf ∧ p.2 ∉ f.branch ∧ p.2.2 ∉ f.suffix ∧ p.2.2.2 ∉ f.top
end
end Short2755.Primary.RootGame.Alias29.External.Next
