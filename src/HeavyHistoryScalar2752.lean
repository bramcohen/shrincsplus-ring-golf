import HeavyHistoryContact2752
import HeavyColumnScalar2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable {n : ℕ}

def single (x : Fin n → Amount) (i : Fin n) :=
  ∏ h, if h = i then (x h).2 else (x h).1

theorem single_zero (x : Fin (n+1) → Amount) :
    single x 0 = (x 0).2 * ∏ i : Fin n, (x i.succ).1 := by
  rw [single,Fin.prod_univ_succ]
  simp only [if_pos rfl,Fin.succ_ne_zero,if_false]

theorem single_succ (x : Fin (n+1) → Amount) (i : Fin n) :
    single x i.succ = (x 0).1 * single (fun j : Fin n => x j.succ) i := by
  rw [single,Fin.prod_univ_succ]
  simp only [Ne.symm (Fin.succ_ne_zero i),if_false,Fin.succ_inj,single]

theorem scalar_eq (x : Fin n → Amount) (u : Amount) :
    ((List.ofFn x).foldl scalar u).2 =
      u.2 * (∏ i, (x i).1) + u.1 * ∑ i, single x i := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.foldl_cons,ih,Fin.prod_univ_succ (fun i => (x i).1),
      Fin.sum_univ_succ (single x),single_zero]
    simp only [single_succ,← mul_sum,scalar]
    ring

theorem single_eq (x : Fin n → Amount) (i : Fin n) :
    single x i = (x i).2 * ∏ h ∈ univ.erase i, (x h).1 := by
  rw [single,← mul_prod_erase _ _ (mem_univ i),if_pos rfl]
  exact congrArg ((x i).2 * ·) (prod_congr rfl fun h hh => if_neg (mem_erase.mp hh).1)

#print axioms single_zero
#print axioms single_succ
#print axioms scalar_eq
#print axioms single_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
