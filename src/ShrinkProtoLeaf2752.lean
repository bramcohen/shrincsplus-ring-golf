import ShrinkProto2752
import Uniform2754ChainCompactFields

namespace ShrinkProto2752
open Uniform2754.ChainCompact
set_option autoImplicit false

theorem leaf (i group off packed word : Nat)
    (h : ∀ j : Fin 64, restore group off packed j.val = fieldAt 1029 word j.val) :
    restore group off packed (i%64) = fieldAt 1029 word (i%64) :=
  h ⟨i%64,Nat.mod_lt _ (by decide)⟩

#print axioms leaf
end ShrinkProto2752
