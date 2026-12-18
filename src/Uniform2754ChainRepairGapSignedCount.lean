import Uniform2754ChainRepairGapPartialSigns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n : ℕ}

theorem rankTest (b : Fin 11) (c : ℕ) (q : Fin n → Choice)
    (a : Fin (radix b.val)) (x : Masks.Mask) :
    avg (fun z : Fin n → Fin (radix b.val) => ∏ j,Masks.ind (clearAt b c (q j) (z j) a x)) =
      ∏ j,stripAt b c (q j) a x := by
  unfold stripAt avg
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

def digitCost (b : Fin 11) (c : ℕ) (d : Mask) (q : Fin n → Choice) :=
  avg fun a : Fin (radix b.val) => ∑ x : Masks.Mask, orientation (fixedMask c d) x *
    ∏ j,stripAt b c (q j) a x

theorem averageTest (b : Fin 11) (c : ℕ) (d : Mask) (q : Fin n → Choice) :
    avg (fun y : Row (Fin n) b => Masks.ind (ShortMask b c d q y)) = digitCost b c d q := by
  rw [avgProd,swapAvg,digitCost]
  refine congrArg avg (funext fun a => ?_)
  simp_rw [signedPartial,←rankTest]
  unfold avg
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]

def maskFee (b : Fin 11) (c u : ℕ) (g : Fin n → Status) (q : Fin n → Choice) :=
  branchFee u b.val c g q * Masks.ind (∀ j,admits c (q j))

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
theorem withoutRanks (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℕ → ℚ)
    (e : Bool) (g : Fin n → Status) :
    menuFee b c u f V e g =
      ∑ v : Routes u b.val f g e, Masks.ind (fits c v.1) *
        (maskFee b c u g (picked v.2.2) * digitCost b c v.1 (picked v.2.2) *
          V g (activeChoices (picked v.2.2)).card) := by
  simp only [menuFee,←averageTest,avg,sum_filter]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun v _ => ?_
  simp only [maskFee,Masks.ind,eligible]
  by_cases h : fits c v.1 <;> by_cases m : ∀ j,admits c (picked v.2.2 j) <;>
    simp [h,m,←sum_filter] <;> ring
#print axioms withoutRanks
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
