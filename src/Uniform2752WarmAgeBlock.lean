import Uniform2752WarmProduct
import Uniform2752WarmAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.BlockFold
set_option autoImplicit false

def unmarkedRows (r : ℚ) (k : ℕ) (F : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, C => lift C r F
  | D+1, C => fun i => substitute r 2 (unmarkedRows r k F D (C+1)) (k-i) i

def ageRows (r : ℚ) (k : ℕ) (F : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, D, C => unmarkedRows r k F D C
  | M+1, D, C => fun i => substitute r 4 (ageRows r k F M D (C+1)) (k-i) i

theorem unmarkedRows_eq (r : ℚ) (k : ℕ) (F : ℕ → ℚ)
    (cut : ∀ n, k ≤ n → F n = 0) (D C : ℕ) :
    unmarkedRows r k F D C = lift D 2 (lift C r F) := by
  induction D generalizing C with
  | zero => rw [unmarkedRows, liftZero]
  | succ D ih =>
    rw [unmarkedRows, ih (C+1)]
    funext i
    exact age_free_step C D r F k cut i

theorem ageRows_eq (r : ℚ) (k : ℕ) (F : ℕ → ℚ)
    (cut : ∀ n, k ≤ n → F n = 0) (M D C : ℕ) :
    ageRows r k F M D C = lift M 4 (lift D 2 (lift C r F)) := by
  induction M generalizing C with
  | zero => rw [ageRows, liftZero, unmarkedRows_eq r k F cut]
  | succ M ih =>
    rw [ageRows, ih (C+1)]
    funext i
    have c : ∀ j, k ≤ j → lift M 4 (lift D 2 (lift C r F)) j = 0 :=
      lift_cut 4 _ k (lift_cut 2 _ k (lift_cut r F k cut C) D) M
    have eq := substitute_eq r 4 _ k c (k-i) i (by omega)
    rw [liftSwap 1 M r 4, liftSwap 1 D r 2, liftPlus 1 C, liftPlus 1 M,
      Nat.add_comm 1 C, Nat.add_comm 1 M] at eq
    exact eq

def agePlanned (s : Marked) (C : ℕ) (r : ℚ) (k : ℕ) (g : Slot → ℚ) : ℚ :=
  dualScan s.base.two s.two fun i h =>
    ageRows r k (fun n => if n < k then g (.inl (compress s n i h)) else 0)
      s.three (s.base.three - s.three) C i

theorem agePlanned_eq (s : Marked) (C : ℕ) (r : ℚ) (k : ℕ) (g : Slot → ℚ) :
    agePlanned s C r k g = planned s C r
      (fun n i h => if n < k then g (.inl (compress s n i h)) else 0) := by
  unfold agePlanned planned
  apply congrArg (dualScan s.base.two s.two)
  funext i h
  let F := fun n : ℕ => if n < k then g (.inl (compress s n i h)) else 0
  have cut : ∀ n, k ≤ n → F n = 0 := fun n hn => if_neg (Nat.not_lt.mpr hn)
  rw [ageRows_eq r k F cut, ← age_scan]
  simp only [dualScan, Nat.add_sub_cancel, F]

def ageBlock (u k q : ℕ) (A : PairCharges) (K : PolicyRow) (p : ℕ) : Kernel Row ℚ :=
  fun V row =>
    let g := fun slot : Slot => rank k q A K p (fun f => f slot) V
    match row with
    | .inl s => agePlanned s (q - s.base.size) (current u (index p)) k g
    | .inr l => g (.inr l)

theorem ageBlock_eq (u k q : ℕ) (A : PairCharges) (K : PolicyRow) (p : ℕ) :
    ageBlock u k q A K p = warmBlock u k q A K p := by
  funext V row
  cases row with
  | inl s =>
    exact agePlanned_eq s (q - s.base.size) (current u (index p)) k
      (fun slot => rank k q A K p (fun f => f slot) V)
  | inr l => rfl

#print axioms unmarkedRows_eq
#print axioms ageRows_eq
#print axioms agePlanned_eq
#print axioms ageBlock_eq

end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
