-- LowDeck
import Uniform2754ChainPrefixProofDeckB4N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit5x1x00 : ∀ t : Fin 3,
    table 5 1 false false t.val =
       (radixFor 16 2 5 1 (6-(5+1)) false false t, slab 16 2 5 1 (6-(5+1)) false false t) :=
  by decide +kernel
private theorem unit5x1x01 : ∀ t : Fin 3,
    table 5 1 false true t.val =
       (radixFor 16 2 5 1 (6-(5+1)) false true t, slab 16 2 5 1 (6-(5+1)) false true t) :=
  by decide +kernel
private theorem unit5x1x10 : ∀ t : Fin 3,
    table 5 1 true false t.val =
       (radixFor 16 2 5 1 (6-(5+1)) true false t, slab 16 2 5 1 (6-(5+1)) true false t) :=
  by decide +kernel
private theorem unit5x1x11 : ∀ t : Fin 3,
    table 5 1 true true t.val =
       (radixFor 16 2 5 1 (6-(5+1)) true true t, slab 16 2 5 1 (6-(5+1)) true true t) :=
  by decide +kernel
theorem cell5x1 : Correct 5 1 := by
  intro i o
  cases i <;> cases o
  · exact unit5x1x00
  · exact unit5x1x01
  · exact unit5x1x10
  · exact unit5x1x11
#print axioms cell5x1
private theorem unit6x0x00 : ∀ t : Fin 3,
    table 6 0 false false t.val =
       (radixFor 16 2 6 0 (6-(6+0)) false false t, slab 16 2 6 0 (6-(6+0)) false false t) :=
  by decide +kernel
private theorem unit6x0x01 : ∀ t : Fin 3,
    table 6 0 false true t.val =
       (radixFor 16 2 6 0 (6-(6+0)) false true t, slab 16 2 6 0 (6-(6+0)) false true t) :=
  by decide +kernel
private theorem unit6x0x10 : ∀ t : Fin 3,
    table 6 0 true false t.val =
       (radixFor 16 2 6 0 (6-(6+0)) true false t, slab 16 2 6 0 (6-(6+0)) true false t) :=
  by decide +kernel
private theorem unit6x0x11 : ∀ t : Fin 3,
    table 6 0 true true t.val =
       (radixFor 16 2 6 0 (6-(6+0)) true true t, slab 16 2 6 0 (6-(6+0)) true true t) :=
  by decide +kernel
theorem cell6x0 : Correct 6 0 := by
  intro i o
  cases i <;> cases o
  · exact unit6x0x00
  · exact unit6x0x01
  · exact unit6x0x10
  · exact unit6x0x11
#print axioms cell6x0
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block4N6
