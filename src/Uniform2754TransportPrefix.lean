import Uniform2754TransportWire
namespace Uniform2754.Menu.Transport
open Finset Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
structure Mark where
 A : Type
 inst : DecidableEq A
 a : Site A Menu.Label
 d : ℕ
 hd : d ≤ 7
attribute [instance] Mark.inst
namespace Mark
variable (m : Mark)
def excluded := m.a.rivals m.d
end Mark
variable {D I S Ω : Type} [Fintype D] [DecidableEq D]
inductive Source (m : D → Mark) (I : Type) where
 | fixed (v : I → Menu.Label)
 | marked (j : D) (slot : I → ↥(m j).a.seen)
def value {m : D → Mark} (x : D → Menu.Label) : Source m I → I → Menu.Label
 | .fixed v => v
 | .marked j slot => fun i => unary (m j).a (m j).d (x j) (slot i)
structure Prefix (D I S : Type) where
 marks : D → Mark
 base : (D → Menu.Label) → Wire.Position → Fin 256 → Bool → Menu.Label
 fields : Field → Source marks I
 ctrl : Control (Read I) S
 start : S
 fuel : ℕ
 shows : Read I → Option Menu.Label ⊕ (Σ j, ↥(marks j).a.seen)
 accept : S × List (Read I) → Prop
namespace Prefix
variable (t : Prefix D I S)
def excluded (j : D) := (t.marks j).excluded
def keys (x : D → Menu.Label) := packet (t.base x) (fun f => value x (t.fields f))
def visible (x : D → Menu.Label) (r : Read I) : Option Menu.Label :=
 match t.shows r with
 | .inl v => v
 | .inr ⟨j,i⟩ => hide (t.marks j).a (t.marks j).d (x j) i.val
def trace (x : D → Menu.Label) := run t.ctrl (t.keys x) (t.visible x) t.fuel t.start []
end Prefix
end
end Uniform2754.Menu.Transport
