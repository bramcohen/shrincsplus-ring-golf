-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit0x4x00 : ∀ t : Fin 3,
    table 0 4 false false t.val =
       (radixFor 16 2 0 4 (6-(0+4)) false false t, slab 16 2 0 4 (6-(0+4)) false false t) :=
  by decide +kernel
private theorem unit0x4x01 : ∀ t : Fin 3,
    table 0 4 false true t.val =
       (radixFor 16 2 0 4 (6-(0+4)) false true t, slab 16 2 0 4 (6-(0+4)) false true t) :=
  by decide +kernel
private theorem unit0x4x10 : ∀ t : Fin 3,
    table 0 4 true false t.val =
       (radixFor 16 2 0 4 (6-(0+4)) true false t, slab 16 2 0 4 (6-(0+4)) true false t) :=
  by decide +kernel
private theorem unit0x4x11 : ∀ t : Fin 3,
    table 0 4 true true t.val =
       (radixFor 16 2 0 4 (6-(0+4)) true true t, slab 16 2 0 4 (6-(0+4)) true true t) :=
  by decide +kernel
theorem cell0x4 : Correct 0 4 := by
  intro i o
  cases i <;> cases o
  · exact unit0x4x00
  · exact unit0x4x01
  · exact unit0x4x10
  · exact unit0x4x11
#print axioms cell0x4
private theorem unit0x5x00 : ∀ t : Fin 3,
    table 0 5 false false t.val =
       (radixFor 16 2 0 5 (6-(0+5)) false false t, slab 16 2 0 5 (6-(0+5)) false false t) :=
  by decide +kernel
private theorem unit0x5x01 : ∀ t : Fin 3,
    table 0 5 false true t.val =
       (radixFor 16 2 0 5 (6-(0+5)) false true t, slab 16 2 0 5 (6-(0+5)) false true t) :=
  by decide +kernel
private theorem unit0x5x10 : ∀ t : Fin 3,
    table 0 5 true false t.val =
       (radixFor 16 2 0 5 (6-(0+5)) true false t, slab 16 2 0 5 (6-(0+5)) true false t) :=
  by decide +kernel
private theorem unit0x5x11 : ∀ t : Fin 3,
    table 0 5 true true t.val =
       (radixFor 16 2 0 5 (6-(0+5)) true true t, slab 16 2 0 5 (6-(0+5)) true true t) :=
  by decide +kernel
theorem cell0x5 : Correct 0 5 := by
  intro i o
  cases i <;> cases o
  · exact unit0x5x00
  · exact unit0x5x01
  · exact unit0x5x10
  · exact unit0x5x11
#print axioms cell0x5
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
