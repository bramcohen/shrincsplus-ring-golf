-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit0x6x00 : ∀ t : Fin 3,
    table 0 6 false false t.val =
       (radixFor 16 2 0 6 (6-(0+6)) false false t, slab 16 2 0 6 (6-(0+6)) false false t) :=
  by decide +kernel
private theorem unit0x6x01 : ∀ t : Fin 3,
    table 0 6 false true t.val =
       (radixFor 16 2 0 6 (6-(0+6)) false true t, slab 16 2 0 6 (6-(0+6)) false true t) :=
  by decide +kernel
private theorem unit0x6x10 : ∀ t : Fin 3,
    table 0 6 true false t.val =
       (radixFor 16 2 0 6 (6-(0+6)) true false t, slab 16 2 0 6 (6-(0+6)) true false t) :=
  by decide +kernel
private theorem unit0x6x11 : ∀ t : Fin 3,
    table 0 6 true true t.val =
       (radixFor 16 2 0 6 (6-(0+6)) true true t, slab 16 2 0 6 (6-(0+6)) true true t) :=
  by decide +kernel
theorem cell0x6 : Correct 0 6 := by
  intro i o
  cases i <;> cases o
  · exact unit0x6x00
  · exact unit0x6x01
  · exact unit0x6x10
  · exact unit0x6x11
#print axioms cell0x6
private theorem unit1x0x00 : ∀ t : Fin 3,
    table 1 0 false false t.val =
       (radixFor 16 2 1 0 (6-(1+0)) false false t, slab 16 2 1 0 (6-(1+0)) false false t) :=
  by decide +kernel
private theorem unit1x0x01 : ∀ t : Fin 3,
    table 1 0 false true t.val =
       (radixFor 16 2 1 0 (6-(1+0)) false true t, slab 16 2 1 0 (6-(1+0)) false true t) :=
  by decide +kernel
private theorem unit1x0x10 : ∀ t : Fin 3,
    table 1 0 true false t.val =
       (radixFor 16 2 1 0 (6-(1+0)) true false t, slab 16 2 1 0 (6-(1+0)) true false t) :=
  by decide +kernel
private theorem unit1x0x11 : ∀ t : Fin 3,
    table 1 0 true true t.val =
       (radixFor 16 2 1 0 (6-(1+0)) true true t, slab 16 2 1 0 (6-(1+0)) true true t) :=
  by decide +kernel
theorem cell1x0 : Correct 1 0 := by
  intro i o
  cases i <;> cases o
  · exact unit1x0x00
  · exact unit1x0x01
  · exact unit1x0x10
  · exact unit1x0x11
#print axioms cell1x0
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
