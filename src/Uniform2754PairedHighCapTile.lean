import Uniform2754PairedHighTileSound
import Uniform2754PairedHighCapSound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 44000

theorem tileClass (y : ℕ) (h : y < 9) :
    within (Tape.size y) (Tape.tag y) ∧
    liftTag (Tape.size y) (Tape.tag y) = Tape.tag y ∧
    classCode (Tape.size y) (Tape.tag y) = y := by
  unfold within
  interval_cases y <;> decide

theorem composeUpper (u b n D y z : ℕ) (L : ℕ → ℕ → ℕ) (U V : ℕ → ℕ)
    (hy : y < 9) (hz : z < 9) (hn : 8 ≤ n) (h : ∀ d, U d ≤ V d) :
    Tape.compose u b D n y z L U ≤ Tape.compose u b D n y z L V := by
  have Y := tileClass y hy
  have Z := tileClass z hz
  let w : Window := ⟨0,0,Tape.size y,Tape.size z,0,Tape.tag y,Tape.tag z⟩
  have hv : validState w n := by
    refine ⟨?_,Y.1,Z.1,?_⟩
    · simp [w,within]
    · have := Y.1.1
      have := Z.1.1
      simp only [w]
      omega
  have p : promote w = w := by
    simp only [promote,w,Y.2.1,Z.2.1]
    rfl
  have m := (massEq u b n w hv p).trans
    (funext fun E => funext fun T => (supplyPoint w u b n E T).symm)
  simp only [w,Nat.sub_zero,Y.2.2,Z.2.2] at m
  rw [composeEq _ _ _ _ _ _ _ _ _ m,composeEq _ _ _ _ _ _ _ _ _ m]
  simp only [Tape.bottom,roundUp,seriesAcc]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro d hd
  apply Nat.mul_le_mul_right
  split
  · exact le_rfl
  exact Nat.mul_le_mul_left _ (h d)

variable {u b q D k cutoff : ℕ} {B C : Tape.Rates} {A : Arrivals}
theorem capVerified (t : ∀ f, f < 3 → checkCheap u b B A k f D (q+1-k-D) cutoff = true)
    (h : checkLocal u b q D B C A k = true) (hk : k+12 ≤ q)
    (f x y z : ℕ) (hf : f < 3) (hx : x < 9)
    (hy : y < if b ≤ 1 then 1 else 9) (hz : z < if b ≤ 2 then 1 else 9) :
    Tape.joined registered u b q D B f k x y z ≤ C false f k x y z := by
  have a := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have r := List.all_eq_true.mp a f (List.mem_range.mpr hf)
  have s := List.all_eq_true.mp r y (List.mem_range.mpr hy)
  have e := of_decide_eq_true (List.all_eq_true.mp s z (List.mem_range.mpr hz))
  have n : 8 ≤ q-k-Tape.size x := by have := (tileClass x hx).1.1; omega
  simp only [cell,Tape.canonEq,Tape.memoEq] at e
  refine le_trans ?_ e
  simp only [Tape.joined,Tape.canonEq]
  apply composeUpper _ _ _ _ _ _ _ _ _ (by split at hy <;> omega) (by split at hz <;> omega) n
  intro d
  split
  · rename_i p
    have l := of_decide_eq_true
      (List.all_eq_true.mp (t f hf) (d-D) (List.mem_range.mpr (by omega)))
    rw [Nat.add_sub_of_le p.1,quickTail] at l
    refine le_trans ?_ l
    split
    · rw [Tape.P2Kernel.Tile.arrivalEq]; exact le_rfl
    exact upperBound _ _ _ _ _ _
  exact le_rfl
#print axioms capVerified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
