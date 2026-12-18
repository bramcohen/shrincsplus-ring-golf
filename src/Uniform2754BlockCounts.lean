import Alias29FastCDF

namespace Uniform2754.Block
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF _root_.Alias29.Alphabet Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1200000

abbrev Rank := Fin 1445

def rev (n : ℕ) : Quad := fun j => 8 - digit (word middle n) j.val

def packRev := acc (fun n => R ^ idx (rev n)) 1445 * shifts

def offers (x : Quad) := packRev / R ^ idx x % R

def full (t : ℕ) := offers (rev t)
def exceptAt (s : Fin 4) (t : ℕ) := offers (fun i => if i=s then 8 else rev t i)
def only (s : Fin 4) (t : ℕ) := offers (fun i => if i=s then rev t i else 8)
def extra (s : Fin 4) (t : ℕ) :=
  full t * 1445 + (exceptAt s t - full t) * only s t

def firstTwo (t : ℕ) := offers (fun i => if i.val < 2 then rev t i else 8)
def partialExit (t : ℕ) :=
  exceptAt 3 t * 1445 + (firstTwo t - exceptAt 3 t) * only 2 t

open scoped Classical
theorem offers_eq (x : Quad) (hx : ∀ i,x i ≤ 8) :
    offers x = (univ.filter fun z : Rank => rev z.val ≤ x).card := by
  have hv : ∀ z : Rank, ∀ i, rev z.val i ≤ 8 := fun z i => Nat.sub_le ..
  have ht : packRev = table (fun z : Rank => rev z.val) * kernel := by
    unfold packRev table
    rw [acc_eq,← Fin.sum_univ_eq_sum_range,shifts_eq]
  rw [offers,ht,prefixCount _ hv (by simp [Rank]) x hx]
end Uniform2754.Block
