-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit1x5x00 : ∀ t : Fin 3,
    table 1 5 false false t.val =
       (radixFor 16 2 1 5 (6-(1+5)) false false t, slab 16 2 1 5 (6-(1+5)) false false t) :=
  by decide +kernel
private theorem unit1x5x01 : ∀ t : Fin 3,
    table 1 5 false true t.val =
       (radixFor 16 2 1 5 (6-(1+5)) false true t, slab 16 2 1 5 (6-(1+5)) false true t) :=
  by decide +kernel
private theorem unit1x5x10 : ∀ t : Fin 3,
    table 1 5 true false t.val =
       (radixFor 16 2 1 5 (6-(1+5)) true false t, slab 16 2 1 5 (6-(1+5)) true false t) :=
  by decide +kernel
private theorem unit1x5x11 : ∀ t : Fin 3,
    table 1 5 true true t.val =
       (radixFor 16 2 1 5 (6-(1+5)) true true t, slab 16 2 1 5 (6-(1+5)) true true t) :=
  by decide +kernel
theorem cell1x5 : Correct 1 5 := by
  intro i o
  cases i <;> cases o
  · exact unit1x5x00
  · exact unit1x5x01
  · exact unit1x5x10
  · exact unit1x5x11
#print axioms cell1x5
private theorem unit2x0x00 : ∀ t : Fin 3,
    table 2 0 false false t.val =
       (radixFor 16 2 2 0 (6-(2+0)) false false t, slab 16 2 2 0 (6-(2+0)) false false t) :=
  by decide +kernel
private theorem unit2x0x01 : ∀ t : Fin 3,
    table 2 0 false true t.val =
       (radixFor 16 2 2 0 (6-(2+0)) false true t, slab 16 2 2 0 (6-(2+0)) false true t) :=
  by decide +kernel
private theorem unit2x0x10 : ∀ t : Fin 3,
    table 2 0 true false t.val =
       (radixFor 16 2 2 0 (6-(2+0)) true false t, slab 16 2 2 0 (6-(2+0)) true false t) :=
  by decide +kernel
private theorem unit2x0x11 : ∀ t : Fin 3,
    table 2 0 true true t.val =
       (radixFor 16 2 2 0 (6-(2+0)) true true t, slab 16 2 2 0 (6-(2+0)) true true t) :=
  by decide +kernel
theorem cell2x0 : Correct 2 0 := by
  intro i o
  cases i <;> cases o
  · exact unit2x0x00
  · exact unit2x0x01
  · exact unit2x0x10
  · exact unit2x0x11
#print axioms cell2x0
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
