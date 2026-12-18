import Alias29BinMass
namespace Short2755.Primary.RootGame.Alias29.Lanes
open Finset
noncomputable section
set_option maxHeartbeats 3000000
structure Frame where
  r : ℕ
  f : ℕ
  added : ℕ
  fallback : Bool
  positive : 0 < r
  cap : r ≤ 2048
  count : f ≤ r
def frac (b : Frame) := (b.f:ℚ)/b.r
def splitMass (b : Frame) (i : ℕ) := (bin b.r b.f i:ℚ)/(b.r*2048)
def cost (l : List Frame) := (l.map Frame.added).sum
def mass (l : List Frame) := (l.map frac).prod
def factor (i : ℕ) : ℚ := 2^16/2^i
def nextLane (i j a : ℕ) := min 65 (i+j-a)
theorem massPos (l : List Frame) : 0 ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    change 0 ≤ frac b * mass l
    exact mul_nonneg (by unfold frac; positivity) ih

theorem roundUp (i j a : ℕ) (ne : nextLane i j a ≠ 0) :
    (1:ℚ)/2^j * (factor i * 2^a) ≤ factor (nextLane i j a) := by
  have u : nextLane i j a + a ≤ i+j := by unfold nextLane at *; omega
  have v := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) u
  rw [pow_add,pow_add] at v
  unfold factor
  field_simp
  nlinarith only [v]

variable (m d x : ℚ)
def pay (l : List Frame) (i : ℕ) :=
  if i = 0 then m*(x*mass l)
  else quote m (d*factor i*2^cost l) (x*mass l)
def replay : List Frame → ℕ → ℚ
  | [],i => pay m d x [] i
  | b::l,i =>
    if i = 0 ∨ b.fallback then frac b * replay l 0
    else ∑ j ∈ range 12, splitMass b j * replay l (nextLane i j b.added)

variable (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
include hm hd hx
theorem linear (l : List Frame) (i : ℕ) :
    pay m d x l i ≤ m*(x*mass l) := by
  unfold pay
  split
  · exact le_rfl
  · exact quoteLinear hm (by unfold factor; positivity) (mul_nonneg hx (massPos l))

theorem oneStep (b : Frame) (l : List Frame) (i : ℕ) (hi : i ≠ 0) :
    pay m d x (b::l) i ≤ ∑ j ∈ range 12, splitMass b j *
      pay m d x l (nextLane i j b.added) := by
  have hq := binQuote b.r b.f b.positive b.cap b.count m
    (d*factor i*2^cost (b::l)) (x*mass l) hm (by unfold factor; positivity)
    (mul_nonneg hx (massPos l))
  rw [pay,if_neg hi,show x*mass (b::l) = x*mass l*frac b by
    change x*(frac b * mass l) = _; ring]
  refine hq.trans (sum_le_sum fun j _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hD : 0 ≤ (1:ℚ)/2^j*(d*factor i*2^cost (b::l)) := by unfold factor; positivity
  rw [pay]
  split
  · exact quoteLinear hm hD (mul_nonneg hx (massPos l))
  · rename_i ne
    refine quoteMono hm hD (mul_nonneg hx (massPos l)) le_rfl ?_
    change 1/2^j*(d*factor i*2^(b.added+cost l)) ≤ _
    rw [pow_add]
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roundUp i j b.added ne) hd)
      (show (0:ℚ) ≤ 2^cost l by positivity)
    exact le_trans (le_of_eq (by ring)) t

theorem upper (l : List Frame) (i : ℕ) : pay m d x l i ≤ replay m d x l i := by
  induction l generalizing i with
  | nil => rw [replay]
  | cons b l ih =>
    rw [replay]
    split
    · refine (linear m d x hm hd hx (b::l) i).trans ?_
      have u := mul_le_mul_of_nonneg_left (ih 0) (show 0 ≤ frac b by unfold frac; positivity)
      rw [pay,if_pos rfl] at u
      change m * (x*(frac b * mass l)) ≤ _
      exact le_trans (le_of_eq (by ring)) u
    · rename_i h
      refine (oneStep m d x hm hd hx b l i (not_or.mp h).1).trans ?_
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (by unfold splitMass; positivity)
theorem start (l : List Frame) :
    quote m (d*2^cost l) (x*mass l) ≤ replay m d x l 16 := by
  simpa [pay,factor] using upper m d x hm hd hx l 16
#print axioms start
end
end Short2755.Primary.RootGame.Alias29.Lanes
