-- LowDeck
import Uniform2754ChainPrefixProofDeckB5N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit4x2x00 : ∀ t : Fin 3,
    table 4 2 false false t.val =
       (radixFor 16 8 4 2 (6-(4+2)) false false t, slab 16 8 4 2 (6-(4+2)) false false t) :=
  by decide +kernel
private theorem unit4x2x01 : ∀ t : Fin 3,
    table 4 2 false true t.val =
       (radixFor 16 8 4 2 (6-(4+2)) false true t, slab 16 8 4 2 (6-(4+2)) false true t) :=
  by decide +kernel
private theorem unit4x2x10 : ∀ t : Fin 3,
    table 4 2 true false t.val =
       (radixFor 16 8 4 2 (6-(4+2)) true false t, slab 16 8 4 2 (6-(4+2)) true false t) :=
  by decide +kernel
private theorem unit4x2x11 : ∀ t : Fin 3,
    table 4 2 true true t.val =
       (radixFor 16 8 4 2 (6-(4+2)) true true t, slab 16 8 4 2 (6-(4+2)) true true t) :=
  by decide +kernel
theorem cell4x2 : Correct 4 2 := by
  intro i o
  cases i <;> cases o
  · exact unit4x2x00
  · exact unit4x2x01
  · exact unit4x2x10
  · exact unit4x2x11
#print axioms cell4x2
private theorem unit5x0x00 : ∀ t : Fin 3,
    table 5 0 false false t.val =
       (radixFor 16 8 5 0 (6-(5+0)) false false t, slab 16 8 5 0 (6-(5+0)) false false t) :=
  by decide +kernel
private theorem unit5x0x01 : ∀ t : Fin 3,
    table 5 0 false true t.val =
       (radixFor 16 8 5 0 (6-(5+0)) false true t, slab 16 8 5 0 (6-(5+0)) false true t) :=
  by decide +kernel
private theorem unit5x0x10 : ∀ t : Fin 3,
    table 5 0 true false t.val =
       (radixFor 16 8 5 0 (6-(5+0)) true false t, slab 16 8 5 0 (6-(5+0)) true false t) :=
  by decide +kernel
private theorem unit5x0x11 : ∀ t : Fin 3,
    table 5 0 true true t.val =
       (radixFor 16 8 5 0 (6-(5+0)) true true t, slab 16 8 5 0 (6-(5+0)) true true t) :=
  by decide +kernel
theorem cell5x0 : Correct 5 0 := by
  intro i o
  cases i <;> cases o
  · exact unit5x0x00
  · exact unit5x0x01
  · exact unit5x0x10
  · exact unit5x0x11
#print axioms cell5x0
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
