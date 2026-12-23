import Uniform2754ChainThreeContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired

open Coins CarrierEvent CarrierEncode.OwnerCode

variable {d a : ℕ}

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

namespace WordCount
open Paths


namespace Columns

def observed (j : Fin 44) : Finset (Fin 11) :=
  univ.filter fun i => 4*i.val < alignedStart j

/-- Each unused block contributes a free digit for the target and every lane. -/
def freeDigits (n : ℕ) (j : Fin 44) : ℕ :=
  ∏ i : Fin 11 with ¬ 4*i.val < alignedStart j, (radix i.val)^(n+2)

theorem ignored (i : Fin 11) (m : ℕ → Demand (n+1))
    (h : ¬ 4*i.val < alignedStart j) :
    total i m (WordCount.times (alignedStart j) i) [] = (radix i.val)^(n+2) := by
  have no : WordCount.times (alignedStart j) i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    simp only [WordCount.times,List.mem_filter,List.mem_range,decide_eq_true_eq] at ha
    omega
  rw [no,total]
  simp [rectangle,masks,Digit,pow_succ,mul_comm]

def shortWords (j : Fin 44) (g : Fin 3 ↪ Fin n) (e : ℕ) :=
  allWords j g e (observed j).toList

theorem splitWords (g : Fin 3 ↪ Fin n) (e : ℕ) (x : Fin (n+1) → History j) :
    value (allWords j g e univ.toList) x =
      freeDigits n j * value (shortWords j g e) x := by
  let f := fun i : Fin 11 => total i (schedule j g e x) (WordCount.times (alignedStart j) i) []
  have aux (l : List (Fin 11)) : value (allWords j g e l) x = ((l.map f).prod : ℕ) := by
    induction l with
    | nil => simp [allWords,constant]
    | cons i l ih => rw [allWords,mul,blockEq,ih,List.map_cons,List.prod_cons,Nat.cast_mul]
  have a : value (shortWords j g e) x = ((∏ i ∈ observed j, f i : ℕ) : ℚ) := by
    rw [shortWords,aux]
    simp
  rw [a,allEq,← Nat.cast_mul]
  congr 1
  change (∏ i, f i) = _
  rw [← prod_filter_mul_prod_filter_not (s := univ) (fun i : Fin 11 => 4*i.val < alignedStart j) f,
    mul_comm]
  exact congrArg (· * ∏ i ∈ observed j, f i)
    (prod_congr rfl fun i hi => ignored i _ (mem_filter.mp hi).2)

open Opening Coins.Account.CarrierPaid
open Reentry.Uniform2754.HighSource.Rolling

theorem shortFold (g : Fin 3 ↪ Fin n) (e : ℕ) (R : Fin (n+1) → Finset (History j))
    (H : Fin (n+1) → Bool) (W : Fin (n+1) → History j → Lane → ℚ) (f : Census → ℚ) :
    foldColumns (allWords j g e univ.toList) R H W f =
      freeDigits n j * foldColumns (shortWords j g e) R H W f := by
  rw [←foldColumnsEq,←foldColumnsEq,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [splitWords,mul_assoc]

#print axioms shortFold

end Columns

end WordCount
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
