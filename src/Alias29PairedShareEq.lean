import Alias29ContactsPairTapeShared
import Alias29ContactsPairTapeMemo

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

/-- The input flag is used only through its nonzero test inside the gain. -/
theorem sharedGain (B : Tape.Rates) (w : Bool) (f a x y : ℕ) :
    Tape.gain B w (if f=2 then 1 else f) a x y = Tape.gain B w f a x y := by
  by_cases h : f=2
  · subst f
    funext o t s
    simp [Tape.gain]
  · rw [if_neg h]

/-- A zero matrix total forces the whole packed integer to vanish.
No restriction on the extracted row is necessary. -/
theorem packedZero (s m n : ℕ) (F : Matrix) (z : sumRows m n F = 0) :
    PairLite.rows s n F m = 0 := by
  simp only [sumRows,seriesAcc] at z
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at z
  simp only [PairLite.rows,leftAcc]
  apply sum_eq_zero
  intro i hi
  have zi := z i hi
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at zi
  rw [sum_eq_zero (fun j hj => by rw [zi j hj,zero_mul]),zero_mul]

theorem roundZero (d : ℕ) : PairLite.roundUp 0 d = 0 := by
  unfold PairLite.roundUp
  by_cases e : d=0
  · simp [e]
  · apply Nat.div_eq_of_lt
    omega

variable (A : Lookup) (h : Complete A)
include h

theorem slabZero (u b k d : ℕ) (w i : Bool)
    (z : capital A u b k d w i = 0) :
    slab A u b k d w i = 0 := by
  rw [capitalEq A h] at z
  rw [slabEq A h]
  exact packedZero _ _ _ _ z

theorem sharingEq (u b : ℕ) (B : Tape.Rates) (w next : Bool) (f k x y d e : ℕ) :
    Tape.sharing A u b B w next f k x y d e =
      Tape.charge A u b B w next f k x y d e := by
  simp only [Tape.sharing,Tape.canonEq,sharedGain,Tape.charge]
  by_cases z : capital A u b k d w (decide (f=2)) = 0
  · rw [if_pos z,slabPay,slabCost,slabZero A h _ _ _ _ _ _ z]
    simp [z,roundZero]
  rw [if_neg z]
  split
  · rename_i p
    rw [slabPay,slabCost,if_pos p]
    rfl
  · rfl

theorem joinedEq (u b q D : ℕ) (B : Tape.Rates) (f k x y z : ℕ) :
    Tape.joined A u b q D B f k x y z = Tape.bundle A u b q D B f k x y z := by
  have same (w next : Bool) (x y d : ℕ) :
      Tape.sharing A u b B w next f k x y d = Tape.charge A u b B w next f k x y d :=
    funext (sharingEq A h u b B w next f k x y d)
  simp only [Tape.joined,Tape.bundle,Tape.canonEq,same]
  rfl

#print axioms sharingEq
#print axioms joinedEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
