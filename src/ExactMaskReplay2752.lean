import Uniform2754PairedLowRaisedPrice

namespace Alias29.PairLite.Tape.P1

def chooseMask (z : Nat) : PickRow := fun k x y t =>
  decide (k<6 ∧ x<9 ∧ y<9 ∧ t<9 ∧
    (z >>> (6*((9*x+y)*9+t)+k)) % 2 = 1)

def exactRun (K : Program) (q D : Nat) : Nat → Rates
  | 0 => memo (fastFinish q)
  | n+1 => memo (directOrWide (K (10-n))
      (joinedStep 16 (10-n) q D (exactRun K q D n)))

theorem exactRun_eq (K : Program) (q D n : Nat) :
    exactRun K q D n = play K q D n := by
  induction n with
  | zero => rw [exactRun, memoEq, fastFinishEq, play]
  | succ n ih =>
    rw [exactRun, memoEq, joinedStepEq, ih, play]
#print axioms exactRun_eq

end Alias29.PairLite.Tape.P1

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired _root_.Alias29.PairLite Tape.P1

theorem ofExact (K : Program) (q D : Nat)
    (h : ∀ k : Fin 3, Tape.P1.opening (Event.width k) q D (exactRun K q D 9)
      ≤ raised k.val q * (Event.width k)^q) : ReplayBound q := by
  refine ⟨D, exactRun K q D 9, K, ?_, h⟩
  rw [exactRun_eq]
  exact fun _ _ _ _ _ _ => le_rfl
#print axioms ofExact

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
