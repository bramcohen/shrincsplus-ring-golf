import Uniform2754PairedHighRun

namespace Alias29.PairLite.Tape.P2Kernel

theorem runHitAppend (g : Wide) (z lo a b f : Nat)
    (left : runHit g z lo a f = true)
    (right : runHit g z (lo + a) b f = true) :
    runHit g z lo (a + b) f = true := by
  unfold runHit at left right ⊢
  rw [List.range_add, List.all_append, List.all_map, left]
  simpa only [Function.comp_def, Nat.add_assoc, Bool.true_and] using right
#print axioms runHitAppend

end Alias29.PairLite.Tape.P2Kernel
