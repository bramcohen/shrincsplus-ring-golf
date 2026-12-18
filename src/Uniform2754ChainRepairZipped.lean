import Uniform2754ChainRepairIntegerTest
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

abbrev Trials (x : Source) (k d : ℕ) := Fin (samples x) × Fin (k+1) × Fin (d+1)
def weight (x : Source) (k d : ℕ) (S : Set4) (t : Trials x k d) :=
  draw x S k d t.2.1.val t.2.2.val t.1
def degree {x : Source} {k d : ℕ} (t : Trials x k d) := t.2.1.val+t.2.2.val
def probe (x : Source) (k d : ℕ) (S : Set4) (R : ℕ) :=
  ∑ a : Fin (samples x),
    let z := four S x a
    (z.1+z.2.1*R)^k * (z.2.2.1+z.2.2.2*R)^d

theorem zipProbe (x : Source) (k d : ℕ) (S : Set4) (R : ℕ) :
    probe x k d S R = pack R (weight x k d S) (degree (x:=x) (k:=k) (d:=d)) := by
  simp only [probe,pack,Fintype.sum_prod_type,weight,degree,draw,splitN4,sum_mul,mul_sum,pow_add]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

theorem unzipProbe (x : Source) (k d : ℕ) (S : Set4) (R i : ℕ)
    (h : probe x k d S 1 < R) (e : i≤k+d) :
    unpack R (probe x k d S R) i=
    ∑ a : Fin (samples x),∑ u∈range (k+1),∑ v∈range (d+1),
       if u+v=i then draw x S k d u v a else 0 := by
  rw [zipProbe] at h ⊢
  simp only [pack,one_pow,mul_one] at h
  rw [_root_.Alias29.Radix.recover R _ _ (k+d+1) (fun t => by unfold degree;omega) h i (by omega)]
  rw [atDegree,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,weight,degree]
  refine sum_congr rfl fun a _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun u _ => ?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun v _ => ?_
  split <;> simp_all
#print axioms unzipProbe

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

