import LateDirectPartition
import LateDirectRangeRead
import LateDirectRoundCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
open Numeric Numeric.Diagonal _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 1800000

theorem walk {f : ℕ → ℕ → Bool} {m : ℕ} (p : Bank.Run.Pass f m)
    (P : ℕ → Prop) (nil : P 0) (step : ∀ a z, P a → f a z = true → P z) : P m := by
  induction p with
  | first => exact nil
  | add _ h ih => exact step _ _ ih h

theorem frame {T : Bank.Run.Tape} {R : Bank.Run.Prices} {u b n : ℕ}
    (p : Bank.Run.PagePass T R u b n) : Block T R u b n :=
  done (walk p.rows (Tested T R u b n) empty (fun _ _ => extend)) p.pool

theorem scanned {U : Bank.Run.Span.Levels} {n p word : ℕ}
    (h : Bank.Run.Pass (Bank.Run.Span.scan U n p word) (n+1)) :
    Scanned U n p word (n+1) :=
  walk h (Scanned U n p word) Numeric.Diagonal.initial (fun _ _ => Numeric.Diagonal.grow)

theorem collect {f : ℕ → Bool} {m : ℕ}
    (h : Bank.Run.Pass (fun a z => Bank.every (fun i => f (a+i)) (z-a)) m) :
    Bank.every f m = true := by
  apply every_of
  refine walk h (fun z => ∀ j < z, f j = true) (by intro j hj; omega) ?_
  intro a z ih ok j hj
  by_cases lt : j < a
  · exact ih j lt
  have q := Bank.every_ok ok (j-a) (by omega)
  rwa [Nat.add_sub_of_le (by omega : a ≤ j)] at q

theorem invoice {D : Bank.Run.Charges} {K : Bank.Run.Directory} {M : Bank.Run.Map}
    {T : Bank.Run.Ends} {P : Bank.Run.Prices} {b n : ℕ}
    (h : Bank.Run.Pass (Bank.Run.testOther T P D b n) (n+1))
    (g : Bank.Run.Pass (Bank.Run.testKept T P D K M b n) D.size) :
    T.tests P D K M b n = true := by
  rw [Bank.Run.Ends.tests,Bool.and_eq_true]
  constructor
  · unfold Bank.Run.Charges.pooledTest
    apply collect
    exact h
  unfold Bank.Run.Charges.detailTest
  apply collect
  exact g

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags.Wire
