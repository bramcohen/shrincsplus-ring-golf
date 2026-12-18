import Uniform2754ChainRepairLinear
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

def march (a b : ℚ) (g : ℕ → ℚ) (j : ℕ) := a*g j+b*g (j+1)

theorem columnSucc (a b : ℚ) (t i : ℕ) (p : i≤t) :
    select8 a b (t+1) (i+1) = a * select8 a b t (i+1) + b * select8 a b t i := by
  by_cases e : i=t
  · subst i
    simp [select8,pow_succ]
    ring
  rw [select8,select8,select8,Nat.choose_succ_succ,Nat.cast_add,
    Nat.add_sub_add_right,show t-i=(t-(i+1))+1 by omega,pow_succ,pow_succ]
  ring

theorem columnZero (a b : ℚ) (t : ℕ) :
    select8 a b (t+1) 0=a*select8 a b t 0 := by simp [select8,pow_succ];ring

theorem marching (a b : ℚ) (t : ℕ) (g : ℕ → ℚ) (j : ℕ) :
    (march a b)^[t] g j = ∑ i∈range (t+1),select8 a b t i*g (j+i) := by
  induction t generalizing j with
  | zero => simp [select8]
  | succ t ih =>
    rw [Function.iterate_succ_apply',march,ih,ih,mul_sum,mul_sum]
    have extra : (∑ i∈range (t+1),a*(select8 a b t i*g (j+i))) =
        ∑ i∈range (t+1+1),a*(select8 a b t i*g (j+i)) := by
      rw [sum_range_succ _ (t+1)]
      simp [select8]
    rw [extra,sum_range_succ' _ (t+1),sum_range_succ' _ (t+1),columnZero]
    rw [add_right_comm,←sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i m
      rw [columnSucc a b t i (by have := mem_range.mp m;omega),
        show j+1+i=j+(i+1) by omega]
      ring
    ring

theorem marchStep (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (W : Chart) (t : ℕ) :
    (stepChart j x fresh)^[t] W S =
      (march (coefficient j x fresh S false) (coefficient j x fresh S true))^[t] (W S) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',stepChart,ih]
    rfl
#print axioms marchStep
#print axioms marching
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

