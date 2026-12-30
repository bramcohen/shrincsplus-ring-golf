import Mathlib.Algebra.Polynomial.Coeff
import Alias29ContactsPairCutMean
import Alias29PinAllBill
import Alias29PinWeight
import Alias29WaveGreedy
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Polynomial
def delta8 (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 => delta8 (fun i => f (i+1)-f i) n
theorem transform8 (A : Finset (Fin 8)) (f : ℕ → ℚ) :
    (∑ B ∈ A.powerset,delta8 f B.card) = f A.card := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i A h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ B ∈ A.powerset,delta8 f (insert i B).card) =
        ∑ B ∈ A.powerset,delta8 (fun n => f (n+1)-f n) B.card := by
      apply sum_congr rfl
      intro B hb
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring
#print axioms transform8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
