import Uniform2754IncompleteTerminalRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots lowerNode upperNode powerSum)
open _root_.Uniform2754.IncompleteEndFold (lin)
variable {r : ℕ}

def Curve (r : ℕ) (f : ℕ → ℚ≥0) : Prop :=
  if r = 0 then f 0 ≤ f 4 else
    let l := lowerNode r
    let b := upperNode r
    let w := 8*(r-1)-r*l
    let m := r*(b-l)
    f 0 ^ m ≤ f l ^ (m-w) * f b ^ w

namespace Curve
theorem gap (nz : r ≠ 0) :
    8*(r-1)-r*lowerNode r < r*(upperNode r-lowerNode r) := by
  unfold lowerNode upperNode
  split_ifs <;> norm_num <;> omega

theorem const (r : ℕ) (x : ℚ≥0) : Curve r (fun _ => x) := by
  unfold Curve
  split
  · exact le_rfl
  dsimp only
  rename_i nz
  rw [←pow_add,Nat.sub_add_cancel (gap nz).le]

theorem sum {ι : Type} {s : Finset ι} {f : ℕ → ι → ℚ≥0}
    (h : ∀ i ∈ s, Curve r (fun e => f e i)) : Curve r (fun e => ∑ i ∈ s, f e i) := by
  by_cases z : r = 0
  · simp only [Curve,if_pos z] at h ⊢
    exact sum_le_sum h
  simp only [Curve,if_neg z] at h ⊢
  exact powerSum s _ _ _ (gap z) h

theorem add {f g : ℕ → ℚ≥0} (a : Curve r f) (b : Curve r g) :
    Curve r (fun e => f e + g e) := by
  have v := sum (r:=r) (s:=univ) (f:=fun e i => if i then f e else g e)
    (fun (i : Bool) _ => by cases i <;> simp [a,b])
  simpa only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] using v

theorem mul {f g : ℕ → ℚ≥0} (a : Curve r f) (b : Curve r g) :
    Curve r (fun e => f e * g e) := by
  by_cases z : r = 0
  · simp only [Curve,if_pos z] at a b ⊢
    exact mul_le_mul' a b
  simp only [Curve,if_neg z,mul_pow] at a b ⊢
  rw [mul_mul_mul_comm]
  exact mul_le_mul' a b

theorem pow {f : ℕ → ℚ≥0} (a : Curve r f) (n : ℕ) : Curve r (fun e => f e ^ n) := by
  induction n with
  | zero => simpa using const r 1
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem cond (p : Prop) [Decidable p] {f g : ℕ → ℚ≥0} (a : Curve r f) (b : Curve r g) :
    Curve r (fun e => if p then f e else g e) := by
  by_cases h : p <;> simp [h,a,b]

end Curve

abbrev Schedule := ℕ → ℕ → ℚ≥0 × ℚ≥0

structure Prices (r : ℕ) (p : Schedule) : Prop where
  plain : ∀ i, Curve r (fun e => (p e i).1)
  mark : ∀ i, Curve r (fun e => (p e i).2)

def actual (R : Roots) (a r i : ℕ) : ℚ≥0 :=
  ⟨marked R a r i,by unfold marked lagPrice; positivity⟩

def rates (R : Roots) (a r : ℕ) : Schedule := fun e i =>
  if e = 0 then
    if r = 0 then _root_.Uniform2754.IncompleteRows.price R a 4 i
    else (2^(a-i),if 9 < i then 0 else actual R a r i)
  else _root_.Uniform2754.IncompleteRows.price R a e i

theorem priced (R : Roots) (a : ℕ) (ha : a ≤ 8) (h : Rates R) (ne : r ≠ 1) (hi : r ≤ 28) : Prices r (rates R a r) := by
  constructor
  · intro i
    have eq (e : ℕ) : (rates R a r e i).1 = (2:ℚ≥0)^(a-i) := by
      unfold rates
      split_ifs <;> rfl
    simp only [eq]
    exact Curve.const _ _
  intro i
  by_cases z : r = 0
  · simp [Curve,rates,z]
  have l : lowerNode r ≠ 0 := by unfold lowerNode; split_ifs <;> decide
  have b : upperNode r ≠ 0 := by unfold upperNode; split_ifs <;> decide
  by_cases d : 9 < i
  · have pos := Nat.zero_lt_of_lt (Curve.gap z)
    simp only [Curve,if_neg z,rates,if_true,if_neg l,if_neg b]
    rw [if_pos d,zero_pow pos.ne']
    positivity
  simp only [Curve,if_neg z,rates,if_true,if_neg l,if_neg b]
  rw [if_neg d]
  apply (NNRat.cast_le (K:=ℚ)).mp
  simp only [NNRat.cast_mul,NNRat.cast_pow]
  exact h.checked a ha r (by omega) hi i (by omega)

#print axioms priced
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
