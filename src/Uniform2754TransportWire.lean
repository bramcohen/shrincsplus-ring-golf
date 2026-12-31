import Mathlib.Data.Fintype.BigOperators
import Uniform2754TransportJoint
import Uniform2754CallsAddress
namespace Uniform2754.Menu.Transport
open Uniform2754.Calls
noncomputable section
set_option maxHeartbeats 1600000
def encode (x : Menu.Label) : Wire.Label :=
 ⟨x.1.val + x.2.val * 2^121, by omega⟩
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
end
end Uniform2754.Menu.Transport
