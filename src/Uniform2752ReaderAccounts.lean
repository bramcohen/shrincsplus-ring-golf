import Uniform2752ReaderInputBill

/-! Quantities for the path estimate. The three counts inspect only
hits, whereas the five fee components inspect every opportunity.
The zero extension applies to both sides of the budget. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Finset Outer.Joint.ExtMeterB
open Outer.Joint.ExtMeterB.Seed (ind J)
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000

structure Account where
  D0 : ℚ
  M : ℚ
  A : ℚ
  Jx : ℚ
  H0 : ℚ
  Z : ℚ
  Hu : ℚ
  star : ℚ

namespace Account

def charge (x : Account) : ℚ :=
  floorQ * x.Jx + x.H0 + middlePrice * x.Z + x.Hu + floorQ * x.star

def blank : Account := ⟨0,0,0,0,0,0,0,0⟩

def keep (live : Prop) (x : Account) := if live then x else blank

theorem zero_fee : blank.charge = 0 := by simp [charge, blank]

theorem kept_charge (live : Prop) (x : Account) :
    (x.keep live).charge = if live then x.charge else 0 := by
  by_cases h : live <;> simp only [keep, h, if_true, if_false, zero_fee]

variable {n : ℕ} {sz : ShrincsGolf.Sizes} {K : Type}
    (v : Fin n → Snapshot sz K) (b : Fin n → Bid) (hit : ℕ → Prop)

def ofWalk : Account where
  D0 := InputBill.count b hit InputBill.low
  M := InputBill.count b hit InputBill.mid
  A := InputBill.count b hit InputBill.high
  Jx := J v
  H0 := ∑ i, (b i).lowFee
  Z := countAt (fun i => (b i).middleLive)
  Hu := ∑ i, (b i).highFee
  star := countAt (fun i => IsPad (v i))

theorem paid : (ofWalk v b hit).charge = pathFee v b := rfl

def Nonnegative (x : Account) :=
  0 ≤ x.D0 ∧ 0 ≤ x.M ∧ 0 ≤ x.A ∧ 0 ≤ x.Z ∧ 0 ≤ x.Jx

theorem nn (live : Prop) : ((ofWalk v b hit).keep live).Nonnegative := by
  unfold keep
  split
  · have nc (p : Bid → Prop) : 0 ≤ InputBill.count b hit p := by
      apply sum_nonneg
      intro i _
      unfold ind
      split <;> norm_num
    exact ⟨nc _,nc _,nc _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

theorem input (live : Prop) (price : ∀ i : Fin n, hit i.val → InputBill.billed (b i)) :
    let x := (ofWalk v b hit).keep live
    ind (live ∧ ∃ i < n, hit i) ≤ x.D0 + x.M + x.A := by
  by_cases h : live
  · simp only [h, keep, if_true, true_and]
    exact InputBill.cover b hit price
  · simp [h, keep, blank, ind]

end Account
end
end Uniform2754.Compiler.Tape.ReaderService
