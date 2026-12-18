import Uniform2754TransportRaw
import Uniform2754CallsAddress
namespace Uniform2754.Menu.Transport
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1600000

def encode (x : Menu.Label) : Wire.Label :=
  ⟨x.1.val + x.2.val * 2^121, by omega⟩

theorem encode_eq {x y : Menu.Label} : encode x = encode y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  have e := congrArg Fin.val h
  simp only [encode] at e
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- A slot is local to one side of a packet at one position and site.
The two ordered operands need not have the same population. -/
inductive Field where
  | step (p : Wire.Position) (j : Fin 2) (i : Fin 256) (d : Fin 7)
  | child (p : Wire.Position) (i : Fin 128) (right : Bool)
  | top (p : Wire.Position) (o : Fin 64) (right : Bool)

inductive Read (I : Type) where
  | quarter (p : Wire.Position) (i : Fin 256) (n : Fin 5)
  | unary (p : Wire.Position) (j : Fin 2) (i : Fin 256) (d : Fin 7) (x : I)
  | half (p : Wire.Position) (i : Fin 128) (x y : I)
  | owner (p : Wire.Position) (o : Fin 64) (x y : I)

variable {I : Type}
def packet (base : Wire.Position → Fin 256 → Bool → Menu.Label)
    (v : Field → I → Menu.Label) : Read I → ℕ
  | .quarter p i n => (Wire.quarter p i n (encode (base p i false)) (encode (base p i true))).packet
  | .unary p j i d x => (Wire.unary p j i d (encode (v (.step p j i d) x))).packet
  | .half p i x y => (Wire.half p i (encode (v (.child p i false) x))
      (encode (v (.child p i true) y))).packet
  | .owner p o x y => (Wire.Root.mk p o (encode (v (.top p o false) x))
      (encode (v (.top p o true) y))).packet

private theorem ringEq {x y : Wire.Ring} : x.packet = y.packet ↔ x = y :=
  ⟨Wire.Ring.unique,congrArg _⟩
private theorem rootEq {x y : Wire.Root} : x.packet = y.packet ↔ x = y :=
  ⟨Wire.Root.unique,congrArg _⟩

theorem packet_same (a b : Wire.Position → Fin 256 → Bool → Menu.Label)
    {v w : Field → I → Menu.Label} (h : ∀ f, Same (v f) (w f)) :
    Same (packet a v) (packet b w) := by
  intro x y
  cases x <;> cases y <;>
    simp only [packet,ringEq,rootEq,Wire.separate,Ne.symm (Wire.separate _ _),
      Wire.quarter,Wire.unary,Wire.half,Wire.Ring.mk.injEq,Wire.Root.mk.injEq,encode_eq] <;>
    try simp only [Fin.mk.injEq, true_and, and_true]
  all_goals
    constructor <;> intro he <;> try omega
  all_goals
    try simp only [Fin.val_inj] at *
  all_goals grind [Same]
#print axioms packet_same
end
end Uniform2754.Menu.Transport
