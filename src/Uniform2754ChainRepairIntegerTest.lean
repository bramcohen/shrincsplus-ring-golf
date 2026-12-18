import Alias29PinAllNumbers4
import Uniform2754ChainRepairDotBound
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

open Paths
abbrev Source := Option (Fin 11)
def samples : Source → ℕ
  | none => 1
  | some j => radix j.val
def divider : Source → ℕ
  | none => 32
  | some j => 16 * radix j.val
def divisor (x : Source) (k d : ℕ) := divider x ^ (k+d) * samples x
def emptyQ (S : Set4) (i : Fin 4) : ℕ := if i∈S then 0 else 1

def four (S : Set4) : (x : Source) → Fin (samples x) → ℕ × ℕ × ℕ × ℕ
  | none, _ => (16*emptyQ S 0+8*emptyQ S 1+4*emptyQ S 2+2*emptyQ S 3,2,
                16*emptyQ S 0+24*emptyQ S 1+28*emptyQ S 2+30*emptyQ S 3+64,30)
  | some j, a => block4 j.val (Paired.testRank j.val a (flag S))

def draw (x : Source) (S : Set4) (k d u v : ℕ) (a : Fin (samples x)) :=
  let w := four S x a
  selN4 w.1 w.2.1 k u * selN4 w.2.2.1 w.2.2.2 d v

theorem dividePos (x : Source) (k d : ℕ) : 0<divisor x k d := by
  cases x with
  | none => simp [divisor,divider,samples]
  | some j =>
    have h := (limits j.val).1
    simp only [divisor,divider,samples]
    positivity

theorem drawVisits (S : Set4) (k d u v : ℕ) (hu : u≤k) (hv : v≤d) :
    select8 (dryRate false S) (wetRate false) k u *
      select8 (dryRate true S) (wetRate true) d v =
      (∑ a,(draw none S k d u v a : ℚ))/divisor none k d := by
  let a : Fin (samples none) := ⟨0,by decide⟩
  let w := four S none a
  have z (i : Fin 4) : (emptyQ S i:ℚ)=hole S i := by simp [emptyQ,hole]
  have h1 : dryRate false S=(w.1:ℚ)/32 := by
    simp only [w,four,dryRate,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul,z]
    push_cast
    ring
  have h2 : wetRate false=(w.2.1:ℚ)/32 := by norm_num [wetRate,w,four]
  have h3 : dryRate true S=(w.2.2.1:ℚ)/32 := by simp [dryRate,w,four,z]
  have h4 : wetRate true=(w.2.2.2:ℚ)/32 := by norm_num [wetRate,w,four]
  have h5 : (32:ℚ) = ((32:ℕ):ℚ) := by norm_num
  rw [h1,h2,h3,h4,h5,selEq4 _ _ _ _ _ hu,selEq4 _ _ _ _ _ hv,div_mul_div_comm,←pow_add]
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · simp only [draw,divisor,samples,divider,Nat.cast_mul,Nat.cast_pow,mul_one,w]
  intro b _ ne
  have l : b.val<1 := b.isLt
  exact False.elim (ne (Fin.ext (by simp [a];omega)))
#print axioms drawVisits

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

