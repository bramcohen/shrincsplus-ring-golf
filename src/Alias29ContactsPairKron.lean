import Alias29ContactsPairProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
def matrixPower (u b q k : ℕ) (n : Bool → ℕ) (m : Mask) (f : Fin 4 → Bool)
    (v : Bool) (d : Mask) (X : ℕ) :=
 (16:ℚ)^q * ∑ y : Fin (radix b), ∑ x : Masks.Mask, orientation d x *
  tallyProduct u b q k n m f v (testRank b y x) X
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
 {u b : ℕ} {p : Pick H} {w : Window} (h : weight g u b p ≠ 0) (r : Fits b g w)
 (m : Mask) (f : Fin 4 → Bool) (v : Bool) (d : Mask)
include h r
theorem matrixEq (X : ℕ) :
  atPower g u b f m p v d X = matrixPower u b (Fintype.card H) w.k (load p) m f v d X := by
 rw [atPower,matrixPower]
 congr 1
 rw [sum_comm]
 apply sum_congr rfl
 intro y _
 rw [sum_comm]
 apply sum_congr rfl
 intro x _
 rw [←mul_sum,allLabels f v _ _ h r]
def readPrice (q b : ℕ) (P : ℕ → ℚ) (F : ℕ → ℚ) :=
 let R := ⌊P 1⌋₊ + 1
 extractSum q b R ⌊P R⌋₊ F
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
