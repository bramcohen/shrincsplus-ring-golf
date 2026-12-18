-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit1x1x00 : ∀ t : Fin 3,
    table 1 1 false false t.val =
       (radixFor 16 2 1 1 (6-(1+1)) false false t, slab 16 2 1 1 (6-(1+1)) false false t) :=
  by decide +kernel
private theorem unit1x1x01 : ∀ t : Fin 3,
    table 1 1 false true t.val =
       (radixFor 16 2 1 1 (6-(1+1)) false true t, slab 16 2 1 1 (6-(1+1)) false true t) :=
  by decide +kernel
private theorem unit1x1x10 : ∀ t : Fin 3,
    table 1 1 true false t.val =
       (radixFor 16 2 1 1 (6-(1+1)) true false t, slab 16 2 1 1 (6-(1+1)) true false t) :=
  by decide +kernel
private theorem unit1x1x11 : ∀ t : Fin 3,
    table 1 1 true true t.val =
       (radixFor 16 2 1 1 (6-(1+1)) true true t, slab 16 2 1 1 (6-(1+1)) true true t) :=
  by decide +kernel
theorem cell1x1 : Correct 1 1 := by
  intro i o
  cases i <;> cases o
  · exact unit1x1x00
  · exact unit1x1x01
  · exact unit1x1x10
  · exact unit1x1x11
#print axioms cell1x1
private theorem unit1x2x00 : ∀ t : Fin 3,
    table 1 2 false false t.val =
       (radixFor 16 2 1 2 (6-(1+2)) false false t, slab 16 2 1 2 (6-(1+2)) false false t) :=
  by decide +kernel
private theorem unit1x2x01 : ∀ t : Fin 3,
    table 1 2 false true t.val =
       (radixFor 16 2 1 2 (6-(1+2)) false true t, slab 16 2 1 2 (6-(1+2)) false true t) :=
  by decide +kernel
private theorem unit1x2x10 : ∀ t : Fin 3,
    table 1 2 true false t.val =
       (radixFor 16 2 1 2 (6-(1+2)) true false t, slab 16 2 1 2 (6-(1+2)) true false t) :=
  by decide +kernel
private theorem unit1x2x11 : ∀ t : Fin 3,
    table 1 2 true true t.val =
       (radixFor 16 2 1 2 (6-(1+2)) true true t, slab 16 2 1 2 (6-(1+2)) true true t) :=
  by decide +kernel
theorem cell1x2 : Correct 1 2 := by
  intro i o
  cases i <;> cases o
  · exact unit1x2x00
  · exact unit1x2x01
  · exact unit1x2x10
  · exact unit1x2x11
#print axioms cell1x2
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
