import Alias29PinAllCoreEq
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

open Paths _root_.Alias29 _root_.Alias29.CDF

def packedPoint (b k d R : ℕ) (m : Masks.Mask) (i : ℕ) :=
  let f := fun j : Fin 4 => if m j then
    _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word (FastRows.lookup b) i) j.val
    else FastRows.cap b+1
  let z := FastEnd.fields b (f 0) (f 1) (f 2) (f 3)
  (z.1+z.2.1*R)^k * (z.2.2.1+z.2.2.2*R)^d

def packedExact (b k d R : ℕ) (m : Masks.Mask) :=
  FastRows.acc (packedPoint b k d R m) (FastRows.radix b)

theorem exactEval (j : Fin 11) (S : Set4) (k d R : ℕ) :
    packedExact j.val k d R (flag S)=probe (some j) k d S R := by
  rw [packedExact,accFast,acc_eq,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  let t := Paired.testRank j.val a (flag S)
  have h (i : Fin 4) : t i≤9 := by
    have z : Paths.cap j.val≤8 := by unfold Paths.cap;split_ifs <;> decide
    exact (Paired.testBound j.val a (flag S) i).trans (by omega)
  have e : (fun i : Fin 4 => if flag S i then
      _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word (FastRows.lookup j.val) a.val) i.val
      else FastRows.cap j.val+1) = t := by
    funext i
    have g : (4*j.val+i.val)%4=i.val := by omega
    simp only [t,Paired.testRank,Paths.vec,Paths.digitAt,g]
    rfl
  simp only [packedPoint,congrFun e 0,congrFun e 1,congrFun e 2,congrFun e 3,fastPieces4,piecesEq4 _ _ h]
  rfl
#print axioms exactEval

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

