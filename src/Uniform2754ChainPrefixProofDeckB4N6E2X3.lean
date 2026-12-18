-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit2x3x00 : ∀ t : Fin 3,
    table 2 3 false false t.val =
       (radixFor 16 2 2 3 (6-(2+3)) false false t, slab 16 2 2 3 (6-(2+3)) false false t) :=
  by decide +kernel
private theorem unit2x3x01 : ∀ t : Fin 3,
    table 2 3 false true t.val =
       (radixFor 16 2 2 3 (6-(2+3)) false true t, slab 16 2 2 3 (6-(2+3)) false true t) :=
  by decide +kernel
private theorem unit2x3x10 : ∀ t : Fin 3,
    table 2 3 true false t.val =
       (radixFor 16 2 2 3 (6-(2+3)) true false t, slab 16 2 2 3 (6-(2+3)) true false t) :=
  by decide +kernel
private theorem unit2x3x11 : ∀ t : Fin 3,
    table 2 3 true true t.val =
       (radixFor 16 2 2 3 (6-(2+3)) true true t, slab 16 2 2 3 (6-(2+3)) true true t) :=
  by decide +kernel
theorem cell2x3 : Correct 2 3 := by
  intro i o
  cases i <;> cases o
  · exact unit2x3x00
  · exact unit2x3x01
  · exact unit2x3x10
  · exact unit2x3x11
#print axioms cell2x3
private theorem unit2x4x00 : ∀ t : Fin 3,
    table 2 4 false false t.val =
       (radixFor 16 2 2 4 (6-(2+4)) false false t, slab 16 2 2 4 (6-(2+4)) false false t) :=
  by decide +kernel
private theorem unit2x4x01 : ∀ t : Fin 3,
    table 2 4 false true t.val =
       (radixFor 16 2 2 4 (6-(2+4)) false true t, slab 16 2 2 4 (6-(2+4)) false true t) :=
  by decide +kernel
private theorem unit2x4x10 : ∀ t : Fin 3,
    table 2 4 true false t.val =
       (radixFor 16 2 2 4 (6-(2+4)) true false t, slab 16 2 2 4 (6-(2+4)) true false t) :=
  by decide +kernel
private theorem unit2x4x11 : ∀ t : Fin 3,
    table 2 4 true true t.val =
       (radixFor 16 2 2 4 (6-(2+4)) true true t, slab 16 2 2 4 (6-(2+4)) true true t) :=
  by decide +kernel
theorem cell2x4 : Correct 2 4 := by
  intro i o
  cases i <;> cases o
  · exact unit2x4x00
  · exact unit2x4x01
  · exact unit2x4x10
  · exact unit2x4x11
#print axioms cell2x4
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
