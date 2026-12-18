import Uniform2754ChainRepairZipped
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

def sampleTerm (x : Source) (S : Set4) (k d u v : ℕ) :=
  match x with
  | none => select8 (dryRate false S) (wetRate false) k u *
              select8 (dryRate true S) (wetRate true) d v
  | some j => moment8 k d u v j (flag S)

theorem drawSample (x : Source) (S : Set4) (k d u v : ℕ) (hu : u≤k) (hv : v≤d) :
    sampleTerm x S k d u v =
      (∑ a,(draw x S k d u v a : ℚ))/divisor x k d := by
  cases x with
  | none => exact drawVisits _ _ _ _ _ hu hv
  | some j => exact sampleEq4 j _ _ _ _ _ hu hv

theorem readColumn (x : Source) (k d : ℕ) (S : Set4) (R i : ℕ)
    (h : probe x k d S 1 < R) (e : i≤k+d) :
    column x k d i S=(unpack R (probe x k d S R) i:ℚ)/divisor x k d := by
  rw [unzipProbe x k d S R i h e]
  push_cast
  conv_rhs => enter [1]; rw [sum_comm]; enter [2,u];rw [sum_comm]
  rw [sum_div]
  refine sum_congr rfl fun u j => ?_
  rw [sum_div]
  refine sum_congr rfl fun v l => ?_
  change sampleTerm x S k d u v * live i (u+v) = _
  rw [drawSample x S k d u v (Nat.le_of_lt_succ (mem_range.mp j))
    (Nat.le_of_lt_succ (mem_range.mp l))]
  by_cases g : u+v=i <;> simp [live,g]
#print axioms readColumn

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

