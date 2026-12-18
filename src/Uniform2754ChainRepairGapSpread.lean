import Uniform2754ChainRepairGapRect
import Uniform2754HighSourceConditional
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
open _root_.Alias29.Digest (Ticket)
variable {k : Fin 3} {n : ℕ}

def gate (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (y : Core k) (a : Fin n → Core k) (s : Ranks (Fin n)) :=
  a∈Fintype.piFinset S ∧ priorDuty z b e a ∧ sameRanks b r s ∧ sameCore (j+1) z y

def localEvent (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) (x : Ticket) (h : Bucket n) :=
  let y := reorder k n (h,x)
  gate j b z e r S y.1 y.2.1 y.2.2.1 ∧ P k n h x

theorem localMean (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (localEvent j b z e r S P x)) =
      avg (fun y => avg (fun a => avg (fun s =>
        Masks.ind (gate j b z e r S y a s)*observedAt k n P y a s))) := by
  unfold probability
  rw [swapAvg,←avgProd (f:=fun y : Bucket n × Ticket =>
    Masks.ind (localEvent j b z e r S P y.2 y.1)),avgCongr (reorder k n),avgProd (A:=Core k)]
  simp only [avgProd (A:=Fin n → Core k),avgProd (A:=Ranks (Fin n)),
    localEvent,Prod.mk.eta,Equiv.apply_symm_apply,indProd,avgTimes,observedAt,Cut.event]

theorem localPrice (j b : ℕ) (z : Core k) (e : Bool) (r : Ranks (Fin n))
    (S : Fin n → Finset (Core k)) (P : Occurrence) :
    avg (fun x => probability (localEvent j b z e r S P x)) =
      volume j b z r * (∑ a∈Fintype.piFinset S,
        entered (routeOf k z) b (resample k n j P z) b r e (routeOf k ∘ a)) /
        (Fintype.card (Fin n → Core k):ℚ) := by
  rw [localMean,swapAvg (A:=Core k) (B:=Fin n → Core k),mul_sum]
  conv_lhs => rw [avg]
  refine congrArg (· / (Fintype.card (Fin n → Core k):ℚ)) ?_
  rw [←sum_subset (subset_univ (Fintype.piFinset S)) (by
    intro a _ h
    simp only [gate,h,false_and,Masks.ind,if_false,zero_mul,avg,sum_const_zero,zero_div])]
  refine sum_congr rfl fun a h => ?_
  rw [weighted,swapAvg (A:=Core k) (B:=Ranks (Fin n))]
  simp only [gate,h,true_and,indProd,mul_assoc,avgTimes]
#print axioms localPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
