-- LowDeck
import Uniform2754ChainPrefixProofDeckB5N6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
private theorem unit3x2x00 : ∀ t : Fin 3,
    table 3 2 false false t.val =
       (radixFor 16 8 3 2 (6-(3+2)) false false t, slab 16 8 3 2 (6-(3+2)) false false t) :=
  by decide +kernel
private theorem unit3x2x01 : ∀ t : Fin 3,
    table 3 2 false true t.val =
       (radixFor 16 8 3 2 (6-(3+2)) false true t, slab 16 8 3 2 (6-(3+2)) false true t) :=
  by decide +kernel
private theorem unit3x2x10 : ∀ t : Fin 3,
    table 3 2 true false t.val =
       (radixFor 16 8 3 2 (6-(3+2)) true false t, slab 16 8 3 2 (6-(3+2)) true false t) :=
  by decide +kernel
private theorem unit3x2x11 : ∀ t : Fin 3,
    table 3 2 true true t.val =
       (radixFor 16 8 3 2 (6-(3+2)) true true t, slab 16 8 3 2 (6-(3+2)) true true t) :=
  by decide +kernel
theorem cell3x2 : Correct 3 2 := by
  intro i o
  cases i <;> cases o
  · exact unit3x2x00
  · exact unit3x2x01
  · exact unit3x2x10
  · exact unit3x2x11
#print axioms cell3x2
private theorem unit3x3x00 : ∀ t : Fin 3,
    table 3 3 false false t.val =
       (radixFor 16 8 3 3 (6-(3+3)) false false t, slab 16 8 3 3 (6-(3+3)) false false t) :=
  by decide +kernel
private theorem unit3x3x01 : ∀ t : Fin 3,
    table 3 3 false true t.val =
       (radixFor 16 8 3 3 (6-(3+3)) false true t, slab 16 8 3 3 (6-(3+3)) false true t) :=
  by decide +kernel
private theorem unit3x3x10 : ∀ t : Fin 3,
    table 3 3 true false t.val =
       (radixFor 16 8 3 3 (6-(3+3)) true false t, slab 16 8 3 3 (6-(3+3)) true false t) :=
  by decide +kernel
private theorem unit3x3x11 : ∀ t : Fin 3,
    table 3 3 true true t.val =
       (radixFor 16 8 3 3 (6-(3+3)) true true t, slab 16 8 3 3 (6-(3+3)) true true t) :=
  by decide +kernel
theorem cell3x3 : Correct 3 3 := by
  intro i o
  cases i <;> cases o
  · exact unit3x3x00
  · exact unit3x3x01
  · exact unit3x3x10
  · exact unit3x3x11
#print axioms cell3x3
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Block5N6
