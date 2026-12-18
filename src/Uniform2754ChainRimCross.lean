import Uniform2754ChainRimDuplex
import Mathlib.Algebra.Polynomial.BigOperators
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

theorem aggregateMul (cs : List Assignment.Block) (w : ℚ) (f : Eval) :
    Assignment.aggregate cs (fun a k => w * f a k) = w * Assignment.aggregate cs f := by
  induction cs generalizing f with
  | nil => rfl
  | cons t cs ih =>
    simp only [Assignment.aggregate,category,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih]
    ring

def kernelCost (s R n H c : ℕ) (cs : List Assignment.Block) (D j : ℕ) : ℚ :=
  ((D.factorial * R.descFactorial s : ℕ):ℚ) * Assignment.aggregate cs (fun a k =>
    if a=D then Signed.mix (sleepers (n-(D+s)) (H-k-s)) (ChainRim.price c) j else 0)

def cross (d e s r : ℕ) (A Y : ℕ → ℚ) (K : ℕ → ℕ → ℚ) :=
  ∑ h ∈ range (d+1), ∑ j ∈ range (e+1),
    (A h * h.choose r) * (Y j * (e-s).descFactorial r) * K (d+(e-s-r)) (h-r+j)

theorem rowCross (d e s R r n H c : ℕ) (cs : List Assignment.Block) (A Y : ℕ → ℚ)
    (ok : s+r ≤ e) :
    rowEval d e s R r cs (fun k => sleepers (n-(d+e-r)) (H-k-s)) c A Y =
    cross d e s r A Y (kernelCost s R n H c cs) := by
  have z : d+e-r = d+(e-s-r)+s := by omega
  let K (i : ℕ) (a k : ℕ) := if a=d+(e-s-r) then
    Signed.mix (sleepers (n-(d+(e-s-r)+s)) (H-k-s)) (ChainRim.price c) i else 0
  have h (b : ℕ) : (fun a k => if a=d+(e-s-r) then Assignment.dot e Y
        (Signed.mix (sleepers (n-(d+(e-s-r)+s)) (H-k-s)) (ChainRim.price c)) b else 0) =
      (fun a k => ∑ j ∈ range (e+1),Y j * K (b+j) a k) := by
    funext a k
    by_cases ha : a=d+(e-s-r) <;> simp [K,ha,Assignment.dot]
  simp only [rowEval,cross,z]
  apply sum_congr rfl
  intro i _
  rw [h,←aggregateSum cs _ (fun j a k => Y j * K (i-r+j) a k),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [aggregateMul cs _ (K _)]
  simp only [kernelCost,K,Nat.cast_mul]
  ring

def firstTable (q d r : ℕ) (A : ℕ → ℚ) : ℚ[X] :=
  ∑ h ∈ range (d+1), C (A h * h.choose r) * Polynomial.X^((q+1)*d+(h-r))

def secondTable (q e s r : ℕ) (Y : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (e+1), C (Y j * (e-s).descFactorial r) * Polynomial.X^((q+1)*(e-s-r)+j)

def maskedCost (q N : ℕ) (K : ℕ → ℕ → ℚ) (p : ℚ[X]) :=
  ∑ a ∈ range (N+1), ∑ b ∈ range (q+1),p.coeff ((q+1)*a+b)*K a b

theorem maskedMono (q N D j : ℕ) (K : ℕ → ℕ → ℚ) (w : ℚ) (hj : j ≤ q) :
    maskedCost q N K (C w * Polynomial.X ^ ((q+1)*D+j)) =
      if D ≤ N then w*K D j else 0 := by
  unfold maskedCost
  have h (a b : ℕ) (hb : b ≤ q) :
      (q+1)*a+b = (q+1)*D+j ↔ a=D ∧ b=j := by
    refine ⟨fun r => ?_,fun ⟨u,v⟩ => by rw [u,v]⟩
    have e := congrArg (fun k => k % (q+1)) r
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] at e
    subst b
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel r),rfl⟩
  have eq (a : ℕ) : (∑ b ∈ range (q+1),(C w * Polynomial.X ^ ((q+1)*D+j)).coeff
       ((q+1)*a+b)*K a b) = if a=D then w*K D j else 0 := by
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · by_cases ha : a = D <;> simp [ha]
    intro b hb ne
    simp [h a b (by simpa using hb),ne]
  simp_rw [eq]
  simp

theorem maskedLarge (q N D j : ℕ) (K : ℕ → ℕ → ℚ) (w : ℚ) (h : N < D) :
    maskedCost q N K (C w * Polynomial.X ^ ((q+1)*D+j)) = 0 := by
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  have e : (q+1)*a+b < (q+1)*D+j := by
    have m := Nat.mul_le_mul_left (q+1) (show a+1 ≤ D by have := mem_range.mp ha; omega)
    rw [Nat.mul_succ] at m
    have := mem_range.mp hb
    omega
  rw [coeff_C_mul_X_pow]
  simp [e.ne]

theorem maskedSum {T : Type} (q N : ℕ) (K : ℕ → ℕ → ℚ) (S : Finset T) (F : T → ℚ[X]) :
    maskedCost q N K (∑ i ∈ S,F i) = ∑ i ∈ S,maskedCost q N K (F i) := by
  simp only [maskedCost,finsetSum_coeff,sum_mul]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem maskedCross (q d e s r N : ℕ) (A Y : ℕ → ℚ) (K : ℕ → ℕ → ℚ)
    (ok : s+r ≤ e) (lim : N+s ≤ q) :
    maskedCost q N K (firstTable q d r A * secondTable q e s r Y) =
      if d+(e-s-r) ≤ N then cross d e s r A Y K else 0 := by
  rw [firstTable,secondTable,sum_mul,maskedSum]
  have eq (h j : ℕ) (hd : h≤d) (he : j≤e) :
      maskedCost q N K
        ((C (A h * h.choose r) * Polynomial.X ^ ((q+1)*d+(h-r))) *
        (C (Y j * (e-s).descFactorial r) * Polynomial.X ^ ((q+1)*(e-s-r)+j))) =
        if d+(e-s-r) ≤ N then
          (A h * h.choose r) * (Y j * (e-s).descFactorial r) *
            K (d+(e-s-r)) (h-r+j) else 0 := by
    rw [mul_mul_mul_comm,←map_mul,←pow_add,
      show (q+1)*d+(h-r)+((q+1)*(e-s-r)+j)=(q+1)*(d+(e-s-r))+(h-r+j) by ring]
    by_cases hh : h < r
    · simp [Nat.choose_eq_zero_of_lt hh,maskedCost]
    by_cases hN : d+(e-s-r) ≤ N
    · exact maskedMono _ _ _ _ K _ (by omega)
    rw [if_neg hN,maskedLarge _ _ _ _ K _ (by omega)]
  by_cases hN : d+(e-s-r) ≤ N
  · rw [if_pos hN,cross]
    apply sum_congr rfl
    intro h hh
    rw [mul_sum,maskedSum]
    apply sum_congr rfl
    intro j hj
    rw [eq _ _ (by simpa using hh) (by simpa using hj),if_pos hN]
  rw [if_neg hN]
  apply sum_eq_zero
  intro h hh
  rw [mul_sum,maskedSum]
  apply sum_eq_zero
  intro j hj
  rw [eq _ _ (by simpa using hh) (by simpa using hj),if_neg hN]

/-- Product of the two differentiated menus. The threshold a ≤ N absorbs the
common-pool availability check. No separate overlap-choice convolution remains. -/
theorem pooled (q d e N R n H c : ℕ) (cs : List Assignment.Block) (A : ℕ → ℚ)
    (Y : ℕ → ℕ → ℚ) (lim : N+R ≤ q) :
    evaluate d e N R n H c cs A Y =
    ∑ s ∈ range (e+1), ∑ r ∈ range (d+1),
      if s ≤ R ∧ r ≤ e-s then
        maskedCost q N (kernelCost s R n H c cs)
          (firstTable q d r A * secondTable q e s r (Y s))
      else 0 := by
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro r hr
  have es := mem_range.mp hs
  have rd := mem_range.mp hr
  by_cases z : s ≤ R ∧ r ≤ e-s
  · rw [if_pos z,maskedCross _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
    by_cases h : d+(e-s-r) ≤ N
    · rw [if_pos h,if_pos (show feasible d e s N R r by unfold feasible; omega)]
      exact rowCross _ _ _ _ _ _ _ _ _ _ _ (by omega)
    rw [if_neg h,if_neg (show ¬feasible d e s N R r by unfold feasible; omega)]
  rw [if_neg z,if_neg (show ¬feasible d e s N R r by unfold feasible; omega)]

