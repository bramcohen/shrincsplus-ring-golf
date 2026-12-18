-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit4x0x00 : ∀ t : Fin 3,
    table 4 0 false false t.val =
       (radixFor 16 2 4 0 (6-(4+0)) false false t, slab 16 2 4 0 (6-(4+0)) false false t) :=
  by decide +kernel
private theorem unit4x0x01 : ∀ t : Fin 3,
    table 4 0 false true t.val =
       (radixFor 16 2 4 0 (6-(4+0)) false true t, slab 16 2 4 0 (6-(4+0)) false true t) :=
  by decide +kernel
private theorem unit4x0x10 : ∀ t : Fin 3,
    table 4 0 true false t.val =
       (radixFor 16 2 4 0 (6-(4+0)) true false t, slab 16 2 4 0 (6-(4+0)) true false t) :=
  by decide +kernel
private theorem unit4x0x11 : ∀ t : Fin 3,
    table 4 0 true true t.val =
       (radixFor 16 2 4 0 (6-(4+0)) true true t, slab 16 2 4 0 (6-(4+0)) true true t) :=
  by decide +kernel
theorem cell4x0 : Correct 4 0 := by
  intro i o
  cases i <;> cases o
  · exact unit4x0x00
  · exact unit4x0x01
  · exact unit4x0x10
  · exact unit4x0x11
#print axioms cell4x0
private theorem unit4x1x00 : ∀ t : Fin 3,
    table 4 1 false false t.val =
       (radixFor 16 2 4 1 (6-(4+1)) false false t, slab 16 2 4 1 (6-(4+1)) false false t) :=
  by decide +kernel
private theorem unit4x1x01 : ∀ t : Fin 3,
    table 4 1 false true t.val =
       (radixFor 16 2 4 1 (6-(4+1)) false true t, slab 16 2 4 1 (6-(4+1)) false true t) :=
  by decide +kernel
private theorem unit4x1x10 : ∀ t : Fin 3,
    table 4 1 true false t.val =
       (radixFor 16 2 4 1 (6-(4+1)) true false t, slab 16 2 4 1 (6-(4+1)) true false t) :=
  by decide +kernel
private theorem unit4x1x11 : ∀ t : Fin 3,
    table 4 1 true true t.val =
       (radixFor 16 2 4 1 (6-(4+1)) true true t, slab 16 2 4 1 (6-(4+1)) true true t) :=
  by decide +kernel
theorem cell4x1 : Correct 4 1 := by
  intro i o
  cases i <;> cases o
  · exact unit4x1x00
  · exact unit4x1x01
  · exact unit4x1x10
  · exact unit4x1x11
#print axioms cell4x1
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
