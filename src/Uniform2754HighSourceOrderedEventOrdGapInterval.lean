import Uniform2754HighSourceOrderedEventOrdGapKernel

/-! A stretch of n+1 sites has n edges between free sites and
two incident edges with prescribed outer occupancy bits. -/
namespace Uniform2754.GapTransfer
noncomputable section

def Kernel.walk (T : Kernel) : ℕ → Pair → Pair
  | 0, x => x
  | n+1, x => T.step (T.walk n x)

variable {T : Kernel} {F : ℝ} (cert : Certified T F)

include cert in
theorem walk_sq (n : ℕ) (x : Pair) : sq (T.walk n x) ≤ (F^n)^2 * sq x := by
  induction n with
  | zero => simp [Kernel.walk]
  | succ n ih =>
    rw [Kernel.walk,pow_succ]
    apply (contract cert _).trans
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg F)).trans_eq (by ring)

include cert in
theorem interval (n : ℕ) {x y : Pair} (hx : sq x ≤ F) (hy : sq y ≤ F) :
    dot x (T.walk n y) ≤ F^(n+1) := by
  have ht := (walk_sq cert n y).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  have hs := mul_le_mul_of_nonneg_left hx (sq_nonneg (F^n))
  apply le_of_mul_le_mul_left _ (show 0 < 2 * F^n from mul_pos (by norm_num) (pow_pos cert.pos _))
  rw [pow_succ]
  generalize T.walk n y = z at *
  simp only [sq,dot] at hs ht ⊢
  nlinarith only [ht,hs,sq_nonneg (F^n*x.1-z.1),sq_nonneg (F^n*x.2-z.2)]

/-- The price checks use only products and comparisons. The caller
provides an off-diagonal entry and endpoint vectors with the indicated
squares, so the test itself needs no square roots. -/
structure Prices (T : Kernel) (F b R : ℝ) : Prop where
  pos : 0 < F
  run : 1 ≤ b
  vacant : R ≤ T.vacant
  hidden : 0 ≤ R
  marked : 0 ≤ T.marked
  cross : b*T.cross^2 = R*T.marked
  left : b*T.vacant + T.marked ≤ b*F
  right : b*T.marked + R ≤ b*F
  det : R*T.marked ≤ b*((F-T.vacant)*(F-T.marked))

variable {b R : ℝ} (p : Prices T F b R)

include p in
theorem Prices.certified : Certified T F := by
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one p.run
  have hv := p.hidden.trans p.vacant
  refine ⟨p.pos,hv,p.marked,?_,?_,?_,?_⟩
  · calc
      _ ≤ b*T.cross^2 := le_mul_of_one_le_left (sq_nonneg _) p.run
      _ = _ := p.cross
      _ ≤ _ := mul_le_mul_of_nonneg_right p.vacant p.marked
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_right p.marked).trans p.left) hb
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_right p.hidden).trans p.right) hb
  exact le_of_mul_le_mul_left (p.cross.le.trans p.det) hb

def endpoint (T : Kernel) (b R : ℝ) (occupied : Bool) :=
  if occupied then b*T.marked + R else b*T.vacant + T.marked

include p in
theorem priced_interval (n : ℕ) (left right : Bool) (x y : Pair)
    (hx : b * sq x = endpoint T b R left) (hy : b * sq y = endpoint T b R right) :
    dot x (T.walk n y) ≤ F^(n+1) := by
  have bound (i : Bool) : endpoint T b R i ≤ b*F := by
    cases i
    · exact p.left
    · exact p.right
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one p.run
  exact interval (Prices.certified p) n (le_of_mul_le_mul_left (hx.le.trans (bound _)) hb)
    (le_of_mul_le_mul_left (hy.le.trans (bound _)) hb)

#print axioms priced_interval
end
end Uniform2754.GapTransfer
