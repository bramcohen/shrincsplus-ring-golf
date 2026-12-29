import RetainAdjoint2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
set_option autoImplicit false
set_option maxHeartbeats 1000000

def reverseFront (R D a : ℕ) (B : Tickets) (v : ℕ) :=
  RetainPacked2752.add (fun i => RetainPacked2752.descend a i *
    (RetainPacked2752.add (fun y => B v i y * R^(D+i-y)) (D+i+1) * (2048*R+8)^(a-i))) (a+1)

theorem sleepy_pow (R M n y : ℕ) (h : n+y ≤ M) :
    sleepy (fun j => R^(M-j)) n n y = R^(M-n-y)*(2048*R+8)^n := by
  induction n generalizing y with
  | zero => simp [sleepy]
  | succ n ih =>
    rw [sleepy, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, ih y (by omega),
      ih (y+1) (by omega), show M-n-y = M-(n+1)-y+1 by omega,
      show M-n-(y+1) = M-(n+1)-y by omega, pow_succ, pow_succ]
    ring

theorem reverseFront_eq (R D a : ℕ) (B : Tickets) (v : ℕ) :
    reverseFront R D a B v =
      ∑ y ∈ range (D+a+1), RetainPacked2752.Products.front D a B v y * R^(D+a-y) := by
  have h := front_dot D a B v (fun y => R^(D+a-y)) 0
  simp only [zero_add] at h
  rw [h, reverseFront, add_eq]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [add_eq, sum_mul]
  apply congrArg (RetainPacked2752.descend a i * ·)
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.mp hy
  rw [sleepy_pow R (D+a) (a-i) y (by omega), show D+a-(a-i) = D+i by omega, mul_assoc]

def reversed (D a : ℕ) (B : Tickets) (v j : ℕ) :=
  RetainPacked2752.Products.front D a B v (D+a-j)

theorem reverse_eval (R D a : ℕ) (B : Tickets) (v : ℕ) :
    reverseFront R D a B v = ∑ j ∈ range (D+a+1), reversed D a B v j * R^j := by
  rw [reverseFront_eq, ← sum_range_reflect (fun j => reversed D a B v j * R^j) (D+a+1)]
  refine sum_congr rfl fun y hy => ?_
  have := mem_range.mp hy
  rw [reversed, show D+a+1-1-y = D+a-y by omega, show D+a-(D+a-y) = y by omega]

theorem reverse_sum (D a : ℕ) (B : Tickets) (v : ℕ) :
    RetainPacked2752.add (reversed D a B v) (D+a+1) = reverseFront 1 D a B v := by
  rw [add_eq, reverse_eval]
  simp

theorem reverse_word (b D a : ℕ) (B : Tickets) (v : ℕ) :
    word b (reversed D a B v) (D+a+1) = reverseFront (2^b) D a B v := by
  simp only [word, add_eq, reverse_eval, pow_mul]

def reverseCorr (D a L : ℕ) (B : Tickets) (v : ℕ) (g : ℕ → ℕ) :=
  let b := ((reverseFront 1 D a B v + 1) * (RetainPacked2752.add g (D+a+L+1) + 1)).log2 + 1
  let p := reverseFront (2^b) D a B v * word b g (D+a+L+1)
  fun z => WarmDigits2752.digit p b (D+a+z)

theorem reverseCorr_eq (D a L : ℕ) (B : Tickets) (v : ℕ) (g : ℕ → ℕ) :
    reverseCorr D a L B v g =
      corr (D+a) L (RetainPacked2752.Products.front D a B v) g := by
  unfold reverseCorr
  simp only [← reverse_sum, ← reverse_word]
  rfl

def reverseColumn (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z : ℕ) :=
  RetainPacked2752.add (fun v => reverseCorr D a L B v (rear on P T v) z) masks

theorem reverseColumn_eq : reverseColumn = RetainPacked2752.Products.column := by
  funext D a on L masks B P T z
  simp only [reverseColumn, RetainPacked2752.Products.column, reverseCorr_eq]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
