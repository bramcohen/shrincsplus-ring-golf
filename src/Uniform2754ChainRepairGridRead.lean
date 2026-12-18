import Uniform2754ChainRepairReadout
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open _root_.Alias29.Radix
abbrev Cells := ℕ → Set4 → ℕ
def normalized (x : Source) (k d : ℕ) (U : Cells) : StatePrice :=
  fun i M => (U i M:ℚ)/divisor x k d

def VerifyGrid (x : Source) (k d R : ℕ) (U : Cells) :=
  ∀ S : Set4,probe x k d S 1<R ∧ ∀ i≤k+d,
    unpack R (probe x k d S R) i = ∑ M : Set4, if S⊆M then U i M else 0

theorem gridValid {x : Source} {k d R : ℕ} {U : Cells}
    (v : VerifyGrid x k d R U) : Checked x k d (normalized x k d U) := by
  intro i h S
  rw [readColumn x k d S R i (v S).1 h, (v S).2 i h, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun M _ => ?_
  by_cases e : S⊆M <;> simp [normalized,e]

theorem rankTest (j : Fin 11) (c N k d R : ℕ) (U : Cells) (Q : StatePrice)
    (P : Ask) (e : VerifyGrid (mode j c (k+d)) k d R U)
    (u : ∀ i≤k+d,∀ M S,covers (mode j c (k+d)) k M S → P N (k+d) i S ≤ Q i M) :
    chart j c P N k d≤
    (∑ i∈range (k+d+1),∑ M : Set4,(U i M:ℚ)*Q i M)/divisor (mode j c (k+d)) k d := by
  refine (dotBound j c N k d _ Q P (gridValid e) ?_ u).trans ?_
  · intro i _ M
    unfold normalized
    positivity
  simp only [dot,normalized,div_mul_eq_mul_div,sum_div]
  exact le_rfl
#print axioms rankTest

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

