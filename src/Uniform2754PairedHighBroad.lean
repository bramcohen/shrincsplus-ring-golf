import Uniform2754PairedHighFirst
namespace Alias29.PairLite.Tape
open Finset FastRows
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem firstBroad (A : Cells) (u q : ℕ) (B : Rates) (f k : ℕ) (hu : 1 < u) :
    price A u 0 q 0 B f k 0 0 0 = charge A u 0 B false true f k 0 0 0 0 := by
  have hp : 0 < den u 0 := by
    simp [den]; omega
  simp only [price,emptyMass,bottom,seriesAcc,Nat.not_lt_zero,if_false]
  rw [sum_eq_single 0]
  · simp [tailCost,peak,exactRound _ _ (pow_pos hp _)]
  · intro d _ hd
    have he : (1:ℕ)/2^d=0 := Nat.div_eq_of_lt (one_lt_pow₀ (by decide) hd)
    simp [he]
  · simp

abbrev Wide := ℕ → ℕ → ℕ
def expand (F : Wide) : Rates := fun _ f k _ _ _ => F f k
def compress (B : Rates) : Wide := fun f k => B true f k 0 0 0
theorem broadGain (B : Rates) (f n x y : ℕ) :
    gain B true f n x y = gain (expand (compress B)) true f n x y := by
  funext o t s
  simp only [gain,Bool.true_or,guarded,if_true,expand,compress]
theorem broadStep (A : Cells) (u b q : ℕ) (B : Rates) :
    broad A u b q B = broad A u b q (expand (compress B)) := by
  funext f k
  simp only [broad,charge,broadGain B]

def wideRoll (A : Cells) (u q : ℕ) : ℕ → Wide
  | 0 => compress (finish q)
  | n+1 => broad A u (10-n) q (expand (wideRoll A u q n))
theorem wideEq (A : Cells) (u q D n : ℕ) :
    compress (roll A u q D n) = wideRoll A u q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roll,wideRoll]
    change broad A u (10-n) q (roll A u q D n) = _
    rw [broadStep A u (10-n) q (roll A u q D n), ih]

theorem broadShared (A : Cells) (u v b q : ℕ) (B : Rates) (hb : 2 ≤ b) :
    broad A u b q B = broad A v b q B := by
  have sp : profile u b = profile v b := by simp [profile,show b ≠ 0 by omega,show b ≠ 1 by omega]
  have st : starts u b = starts v b := by simp [starts,show b ≠ 0 by omega,show b ≠ 1 by omega]
  funext f k
  have hw (d e : ℕ) (i : Bool) : weights A u b k d true i e = weights A v b k d true i e := by
    unfold weights
    apply congrArg flat
    funext o a s
    simp only [kernel,narrow,PairLite.broad,blockPoly,basis,sp,st]
  simp only [broad,charge,slabPay,slabCost,slab,capital,key,fullEntry,hw,st]

theorem wideShared (A : Cells) (u v q n : ℕ) (h : n ≤ 9) :
    wideRoll A u q n = wideRoll A v q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wideRoll,wideRoll,ih (by omega)]
    exact broadShared A _ _ _ _ _ (by omega)

def highStart (A : Cells) (u q : ℕ) (f k : ℕ) :=
  let shared := wideRoll A 16 q 9
  let follow := broad A u 1 q (expand shared)
  charge A u 0 (expand follow) false true f k 0 0 0 0

theorem highStartEq (A : Cells) (u q f k : ℕ) (hu : 1 < u) :
    bill A u q 0 0 false f k 0 0 0 = highStart A u q f k := by
  change price A u 0 q 0 (roll A u q 0 10) f k 0 0 0 = _
  rw [firstBroad _ _ _ _ _ _ hu]
  simp only [highStart,charge,broadGain (roll A u q 0 10),wideEq]
  rw [show wideRoll A u q 10 = broad A u 1 q (expand (wideRoll A 16 q 9)) by
    rw [wideRoll,wideShared A u 16 q 9 (by decide)]]
#print axioms highStartEq
end Alias29.PairLite.Tape
