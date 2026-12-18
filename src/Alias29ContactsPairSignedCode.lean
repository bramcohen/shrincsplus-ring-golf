import Alias29ContactsPairCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask) (R : ℕ)
def orientInt (d : Mask) (x : Masks.Mask) : ℤ :=
  ∏ i : Fin 4, if i ∈ d then if x i then 1 else 0 else if x i then -1 else 1
def integralCode : ℤ :=
  ∑ y : Fin (radix b), ∑ x : Masks.Mask,
    orientInt d x * codeTerm u b k n m v (testRank b y x) R

theorem intEq (x : Masks.Mask) : (orientInt d x:ℚ) = orientation d x := by
  unfold orientation orientInt polarity
  simp

theorem testBound (y : Fin (radix b)) (x : Masks.Mask) :
    ∀ i, testRank b y x i ≤ cap b+1 := by
  intro i
  unfold testRank;split
  · exact le_trans (Paths.bounded _ _ _) (Nat.le_succ _)
  exact le_rfl

theorem panelInt : (integralCode u b k n m v d R:ℚ) = panelPower u b k n m v d R := by
  rw [panelFold]
  simp only [integralCode,Int.cast_sum,Int.cast_mul,Int.cast_natCast,intEq,mul_sum]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [codeEq _ _ _ _ _ _ _ _ (testBound b y x)]
  ring

def natCode := (integralCode u b k n m v d R).toNat

theorem natEq : (natCode u b k n m v d R:ℚ) = panelPower u b k n m v d R := by
  have g := (panelInt u b k n m v d R).trans (powerPanel u b k n m v d R)
  have w : integralCode u b k n m v d R =
      (_root_.Alias29.Radix.pack R (whole u b k n m v d) (indexOf u b k n m):ℤ) := by
    exact_mod_cast g
  rw [natCode,w,Int.toNat_natCast,powerPanel]

def unitCoeff (s : ℕ) :=
  let Z := natCode u b k n m v d 1 +1
  _root_.Alias29.Radix.unpack Z (natCode u b k n m v d Z) s

def commonUnit :=
  ((16:ℚ)^populationSize k n * radix b)*(radix b:ℚ)^populationSize k n * 16

theorem unitEq (F : ℕ → ℚ) :
    ticketPrice u b k n m v d F =
      (∑ i ∈ range (populationSize k n+1), (unitCoeff u b k n m v d i:ℚ)*F i) / commonUnit b k n := by
  unfold ticketPrice readPrice extractSum commonUnit unitCoeff
  simp only [←natEq,Nat.floor_natCast,←div_mul_eq_div_div]
  rw [show Fintype.card (Bits 4)=16 by simp [Bits]]
  norm_num
#print axioms unitEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
