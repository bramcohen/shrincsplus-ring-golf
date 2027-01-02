import Uniform2754ChainRepairGapStencil
import Alias29ContactsPairCDF
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open _root_.Alias29.CDF
namespace Single
variable {n : ℕ}
def fixedMask (c : ℕ) (d : Mask) := univ.filter (fun i : Fin 4 => c ≤ i.val ∨ i∈d)
def clearAt (b : Fin 11) (c : ℕ) (q : Choice) (z a : Fin (radix b.val)) (x : Masks.Mask) :=
  ∀ i : Fin 4,x i=true → ¬(i.val ≤ c ∧ vec b.val a i <
    (q.run.atSlot i.val).bid (cap b.val) (vec b.val z i))
def stripAt (b : Fin 11) (c : ℕ) (q : Choice) (a : Fin (radix b.val)) (x : Masks.Mask) :=
  avg (fun z => Masks.ind (clearAt b c q z a x))

theorem stripCount (b : Fin 11) (c : ℕ) (q : Choice) (a : Fin (radix b.val)) (x : Masks.Mask)
    (v : q.run.valid) :
    stripAt b c q a x =
      oneCount b.val q (testRank b.val a (fun i => decide (i.val ≤ c) && x i)) / (radix b.val:ℚ) := by
  let m := fun i : Fin 4 => decide (i.val ≤ c) && x i
  have l (i) : testRank b.val a m i ≤ cap b.val+1 := by
    have := Paths.bounded b.val a (4*b.val+i.val)
    unfold testRank vec
    split <;> omega
  rw [stripAt,avg,Fintype.card_fin,countValue b.val _ q l]
  refine congrArg (fun t : ℚ => t / (radix b.val:ℚ)) ?_
  refine sum_congr rfl fun z _ => congrArg Masks.ind (propext ?_)
  rw [offerIff,Paths.visits,Paths.sends,← forall_and]
  apply forall_congr'
  intro i
  rw [← q.run.capTest 1 v i (cap b.val) (vec b.val z i)]
  have k : vec b.val z i ≤ cap b.val := Paths.bounded b.val z _
  have h : vec b.val a i ≤ cap b.val := Paths.bounded b.val a _
  cases e : q.run.atSlot i.val <;> cases w : x i <;>
    by_cases t : i.val ≤ c <;> simp [testRank,m,t,w,Event.bid] <;> omega

theorem signedPartial (b : Fin 11) (c : ℕ) (d : Mask) (q : Fin n → Choice)
    (z : Fin n → Fin (radix b.val)) (a : Fin (radix b.val)) :
    Masks.ind (ShortMask b c d q (z,a)) =
      ∑ x : Masks.Mask, orientation (fixedMask c d) x *
        ∏ j,Masks.ind (clearAt b c (q j) (z j) a x) := by
  let R (i : Fin 4) (j : Fin n) := i.val ≤ c ∧ vec b.val a i <
    ((q j).run.atSlot i.val).bid (cap b.val) (vec b.val (z j) i)
  have eq : ShortMask b c d q (z,a) = (∀ i : Fin 4,(∃ j,R i j) ↔ i∉fixedMask c d) := by
    unfold ShortMask
    apply propext
    apply forall_congr'
    intro i
    by_cases h : i.val ≤ c
    · simp [R,h,fixedMask,hitAt,not_or]
    simp [R,h,fixedMask,le_of_not_ge h]
  rw [eq,Masks.allProduct]
  simp only [signOne]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ)]
  simp only [clearAt,orientation,Masks.allProduct,R]
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
