import Uniform2754PairedHighTailCap
import Uniform2754PairedHighSlices
namespace Alias29.PairLite.Tape.P2Kernel.Tile
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem byMass (u b k d : ℕ) (i : Bool) (g : Gain) (e : ℕ) (he : e ≤ d) :
    slabPay registered u b k d false i g e ≤
    roundUp (capital registered u b k d false i * acc (flat g) (nr k d)) (unit b (k+d)) := by
  have em : e < groups false d := by simpa [groups] using Nat.lt_succ_of_le he
  rw [slabPayEq registered registered_ok,paid,contracted,dotEq _ _ _ _ _ _ em,
    capitalEq registered registered_ok,sumRows,seriesAcc,seriesAcc]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  let m := nr k d
  let a := weights registered u b k d false i
  have row : acc (a e) m ≤ ∑ j ∈ range (groups false d), acc (a j) m :=
    single_le_sum (f:=fun j => acc (a j) m) (fun _ _ => Nat.zero_le _) (mem_range.mpr em)
  apply le_trans _ (Nat.mul_le_mul_right _ row)
  rw [seriesAcc,sum_mul]
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (single_le_sum (f:=flat g) (fun _ _ => Nat.zero_le _) hj)

theorem peakBound (x : ℕ → ℕ) (d top : ℕ) (h : ∀ e, e ≤ d → x e ≤ top) : peak x d ≤ top := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    rw [peak]
    exact max_le (h _ le_rfl) (ih fun e he => h e (by omega))

theorem upperBound (u b : ℕ) (B : Rates) (f k d : ℕ) :
    narrow u b B f k d ≤ upper u b B f k d := by
  apply peakBound
  intro e he
  rw [sharingEq registered registered_ok,charge]
  have h : gain B true f (k+d) 0 0 = reducedGain B f := P2.reducedEq B f (k+d) 0 0
  rw [h,upper,canonEq]
  exact byMass u b k d _ _ e he
#print axioms upperBound
end Alias29.PairLite.Tape.P2Kernel.Tile
