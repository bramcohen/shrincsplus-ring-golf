import Uniform2754ChainRadiusProofRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

theorem stZero (J : ℕ) (C : Finset Wide.Ticket) (f : ℕ → ℕ → Move) (n h k : ℕ) :
    stList J C f n h k (fun _ => 0) = 0 := by
  induction n generalizing h k with
  | zero => simp [stList]
  | succ n ih =>
    rw [stList]
    split
    · rfl
    cases f h k <;> simp [ih]

theorem stackZero (J C : Fin 4 → ℕ) (rule : Rules) (fuel : ℕ) (ds : List (Fin 4)) :
    stackList J C rule fuel ds (fun _ => 0) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [stackList,ih,stZero]

theorem fineZero (q z total limit : ℕ) (v : Fin 4 → Prop) (rule : Rules) (fuel : ℕ) :
    PackedRow.fine q z total limit v rule fuel (fun _ => 0) = 0 := by
  unfold PackedRow.fine
  cases e : History2754.firstLoss v [0,1,2,3] <;> simp [ite_apply,stZero,stackZero]

theorem maskZero (c : Context) (q z limit : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) (shift : Bool) (ns : List ℕ)
    (bound : c.common < ns.length + (if shift then 1 else 0)) :
    PackedRow.oneMask c q z limit debits d m v s shift ns = 0 := by
  have endZero (a l : Cards) : PackedRow.finalPrice c d shift ns a l = 0 := by
    have h : c.common < (input d shift ns a).length := by
      cases shift <;> simp [input] at * <;> omega
    unfold PackedRow.finalPrice listPrice
    dsimp only
    split
    · unfold ChainRim.evaluate
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg (fun e => Nat.not_le_of_lt h e.1)
    rfl
  unfold PackedRow.oneMask
  simp only [endZero,fineZero,stackZero]

theorem runZero (c : Context) (q limit withheld : ℕ) (debits : Fin 4 → ℕ) (d : Fin 4)
    (m v : Mask) (s : Selection) (b : ℕ) (low : c.common ≤ b)
    (plain : empty s.first s.depth 254 (Ordinary2754.Second.need q (Ordinary2754.cap q)
      (28+d.val+1) 512 - withheld) b = true)
    (shift : empty s.first s.depth 254
      (256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-withheld) (b-1) = true) :
    PackedRow.run c q limit withheld debits d m v s = 0 := by
  unfold PackedRow.run
  dsimp only
  rw [skip plain (fun ns h => maskZero _ _ _ _ _ _ _ _ _ false ns (by simp;omega)),
      skip shift (fun ns h => maskZero _ _ _ _ _ _ _ _ _ true ns (by simp;omega)),add_zero]

theorem zero3 (c : Context) (limit : ℕ) (debits : Fin 4 → ℕ) (m v : Mask)
    (low : c.common ≤ 1) :
    PackedRow.run c 3 limit 0 debits 0 m v (program 3 0) = 0 :=
  runZero c _ _ _ _ _ _ _ _ 1 low (by decide +kernel) (by decide +kernel)

#print axioms zero3
end Sparse
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
