import Uniform2754ChainOrderedProofStop
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill

def stopHere (j : Fin 44) (m : Fin 9) :=
  (j.val = 32 ∧ m.val + 3 ≤ 8) ∨ (33 ≤ j.val ∧ j.val ≤ 35 ∧ m.val + 3 ≤ 6)

structure Row where
  m : Fin 9
  generation : ℕ
  depth : ℕ
  generationCap : generation ≤ 8
  fair : Ticket → ℚ

def Row.bits (a : Row) := min a.generation (a.depth+1)
def Row.lift (a : Row) (j : Fin 44) (r : Ticket) :=
  if stopHere j a.m then
    if pattern j.val a.depth a.bits r then (2:ℚ)^a.bits * a.fair r else 0
  else (2:ℚ)^a.generation * a.fair r

def Row.bill (a : Row) (j : Fin 44) :=
  (if stopHere j a.m then 1 else (2:ℚ)^a.generation) * avg a.fair

theorem Row.exactBill (a : Row) (j : Fin 44)
    (f : stopHere j a.m → Free j.val a.bits a.fair) :
    avg (a.lift j) = a.bill j := by
  by_cases h : stopHere j a.m
  · have t : j.val+1+a.bits ≤ 46 := by
      have := a.generationCap
      unfold stopHere at h
      unfold bits
      omega
    simp only [lift,bill,h,if_true,one_mul,avg]
    rw [←price j.val a.depth a.bits a.fair t (f h),keep,mul_sum]
    simp [mul_ite]
  unfold lift; simp only [bill,h,if_false,avgTimes]

def event (j : Fin 44) (k : Fin 3) (i : Fin 28) (r : Ticket) :=
  ∑ m : Fin 9, if ordered j m then
    avg (fun b : Bucket (i.val+1) => Masks.ind (completeClass j.val (span j.val)
      (span_le _) m k (i.val+1) b r)) else 0

theorem swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg fun a => f a b) := by
  simp only [avg,←sum_div]
  rw [sum_comm,div_right_comm]

theorem directEvent (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    direct j k i = scale k i * (Load.unitCap k * avg (event j k i)) := by
  unfold direct event
  rw [avgSeries,mul_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases h : ordered j m
  · simp only [h,if_true,part,OrbitLimits.Suffix.AnyCut.Forest.Physical.piece,occurrenceCost,avgTimes]
    rw [swap]
  simp [h,avg]

theorem directUpper {α : Type} [Fintype α] (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (rows : α → Row)
    (f : ∀ a, stopHere j (rows a).m → Free j.val (rows a).bits (rows a).fair)
    (h : ∀ r, event j k i r ≤ ∑ a, (rows a).lift j r) :
    direct j k i ≤ scale k i * (Load.unitCap k * ∑ a, (rows a).bill j) := by
  rw [directEvent]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  simp_rw [←Row.exactBill _ j (f _)]
  rw [←avgSeries (fun r a => (rows a).lift j r)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun r _ => h r) (Nat.cast_nonneg _)

#print axioms directUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
