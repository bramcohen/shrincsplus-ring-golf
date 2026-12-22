import Uniform2754ChainWarmProofTraceLight
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

/-- d is the intended digit at position j. The same budget m bounds d
and the lower positions after scaling by one extra base. -/
def Place (j x d m : Nat) : Prop :=
  d ≤ m ∧ ∃ r k, x = r + (d + k*large)*large^j ∧ r*large ≤ m*large^j

namespace Place
variable {j x d m y e v : Nat}

theorem zero (j : Nat) : Place j 0 0 0 :=
  ⟨Nat.le_refl _,0,0,by simp,by simp⟩

theorem add (p : Place j x d m) (q : Place j y e v) :
    Place j (x+y) (d+e) (m+v) := by
  obtain ⟨h,r,k,rfl,a⟩ := p
  obtain ⟨g,s,l,rfl,b⟩ := q
  refine ⟨Nat.add_le_add h g,r+s,k+l,?_,?_⟩
  · simp only [Nat.add_mul]
    ac_rfl
  · rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add a b

theorem scale (p : Place j x d m) (w : Nat) :
    Place j (w*x) (w*d) (w*m) := by
  obtain ⟨h,r,k,rfl,a⟩ := p
  refine ⟨Nat.mul_le_mul_left w h,w*r,w*k,?_,?_⟩
  · simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_mul]
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ a

theorem read (p : Place j x d m) (h : m < large) : Bits.part 1024 x j = d := by
  obtain ⟨u,r,k,rfl,a⟩ := p
  have pos : 0 < large := Nat.two_pow_pos _
  have t : r < large^j := by
    have c := Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos pos))
    rw [Nat.mul_comm large] at c
    exact Nat.lt_of_mul_lt_mul_right c
  rw [Bits.part,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  change (r+(d+k*large)*large^j)/large^j % large = d
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos pos),Nat.div_eq_of_lt t,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt u h)]

theorem single (j i x : Nat) : Place j (x*large^i) (if j=i then x else 0) x := by
  have pos : 0 < large := Nat.two_pow_pos _
  by_cases h : j=i
  · subst j
    exact ⟨by simp,0,0,by simp,by simp⟩
  rw [if_neg h]
  by_cases lt : i < j
  · refine ⟨Nat.zero_le _,x*large^i,0,by simp,?_⟩
    rw [Nat.mul_assoc,←Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos lt)
  refine ⟨Nat.zero_le _,0,x*large^(i-j-1),?_,by simp⟩
  simp only [Nat.zero_add,Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add]
  rw [show i-j-1+1+j = i by omega]

theorem sum (n : Nat) (f g b : Nat → Nat) (h : ∀ i, i < n → Place j (f i) (g i) (b i)) :
    Place j (addN f n) (addN g n) (addN b n) := by
  induction n with
  | zero => exact zero j
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

#print axioms read
end Place
end WarmCore.Intake.Light.Bulk
