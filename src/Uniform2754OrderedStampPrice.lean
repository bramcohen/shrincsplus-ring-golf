import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}


structure Group where
  visit : Visit
  marked : ℕ
  plain : ℕ

def Group.sizes (u : Group) : Sizes :=
  [(decide u.visit.now,u.marked),(decide u.visit.now,u.plain)]

def Group.fee (u : Group) :=
  u.visit.fee 1 true ^ u.marked * u.visit.fee 1 false ^ u.plain

def Group.price (u : Group) :=
  u.fee / ((u.marked.factorial:ℚ) * u.plain.factorial)

def summarizeStamp (R : Finset (Fin n)) (x : Visit × Finset (Fin n)) : Group :=
  ⟨x.1,(x.2∩R).card,(x.2\R).card⟩

variable (R : Finset (Fin n)) (X : Stamps (Fin n))

theorem sizesEq :
    stType (splitMarks R X) = (X.map (summarizeStamp R)).flatMap Group.sizes := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,U⟩ := x
    simp only [stType] at ih
    simp only [stType,splitMarks,List.map_cons,List.flatMap_cons,Group.sizes,ih,
      summarizeStamp,List.cons_append,List.nil_append]

theorem priceEq :
    stampFees R X / (perm (stType (splitMarks R X)):ℚ) =
      ((X.map (summarizeStamp R)).map Group.price).prod := by
  induction X with
  | nil => simp [stampFees,stType,splitMarks,perm]
  | cons x xs ih =>
    obtain ⟨v,U⟩ := x
    rw [List.map_cons,List.map_cons,List.prod_cons,←ih,stampFees]
    simp only [splitMarks,stType,List.map_cons,perm,Nat.cast_mul,Group.price,
      Group.fee,summarizeStamp]
    rw [←mul_div_mul_comm]
    simp only [mul_assoc]

#print axioms sizesEq
#print axioms priceEq
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
