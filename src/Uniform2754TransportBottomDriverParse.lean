import Uniform2754TransportQueueSiteAnswers
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

namespace RequestView
private theorem ring_eq {i j : Wire.Ring} : i.packet = j.packet ↔ i = j :=
  ⟨Wire.Ring.unique,congrArg _⟩
private theorem root_eq {i j : Wire.Root} : i.packet = j.packet ↔ i = j :=
  ⟨Wire.Root.unique,congrArg _⟩

/-- The packet itself determines the ordered operands. No menu, selector
or oracle table is available to this decoder. -/
theorem unique {b c : Base} {v z : Field → Half → Menu.Label} {r s : Read Half}
    (h : packet b v r = packet c z s) : form v r = form z s := by
  cases r <;> cases s <;>
    simp only [packet,ring_eq,root_eq,Wire.separate,Ne.symm (Wire.separate _ _),
      Wire.quarter,Wire.unary,Wire.half,Wire.Ring.mk.injEq,Wire.Root.mk.injEq,encode_eq,
      Fin.mk.injEq] at h <;> simp [form] <;> first | contradiction | grind

def parse (n : ℕ) : Read Menu.Label :=
  if h : ∃ t, ∃ b : Base, ∃ v : Field → Half → Menu.Label, ∃ r : Read Half,
      n = packet b v r ∧ t = form v r then h.choose else .quarter 0 0 0

theorem parse_eq (b : Base) (v : Field → Half → Menu.Label) (r : Read Half) :
    parse (packet b v r) = form v r := by
  unfold parse
  split
  · rename_i h
    obtain ⟨_,_,_,eq,he⟩ := h.choose_spec
    exact he.trans (unique eq.symm)
  · rename_i h
    exact (h ⟨_,b,v,r,rfl,rfl⟩).elim
end RequestView

variable {K S : Type} (w : Layout K)

def portIndex : Port K → Option (K × Coord)
  | .q k b c d => some (k,.inl (b,c,⟨d.val+1,by omega⟩))
  | .h k b d => some (k,.inr (b,d))
  | .pair k b c => some (k,.inl (b,c,0))
  | .top .. => none

def operandIndex : Field → Option (K × Coord) :=
  Function.extend w.field portIndex (fun _ => none)

theorem operandIndex_eq (p : Port K) : w.operandIndex (w.field p) = portIndex p :=
  w.finj.extend_apply _ _ _

variable (E : K × Coord → Finset Menu.Label) (released : K × Coord → Bool)

def candidate (f : Field) (v : Menu.Label) : Option ((K × Coord) × Menu.Label) :=
  match w.operandIndex f with
  | none => none
  | some j => if released j = false ∧ v ∉ E j then some (j,v) else none

def classify : Read Menu.Label → Option ((K × Coord) × Menu.Label)
  | .unary p j i d x => w.candidate E released (.step p j i d) x
  | .half p i x y =>
    (w.candidate E released (.child p i false) x).or (w.candidate E released (.child p i true) y)
  | _ => none

def firstOperand (n : ℕ) := w.classify E released (RequestView.parse n)

#print axioms RequestView.parse_eq
end
end Uniform2754.Menu.Transport.QueueSite.Layout
