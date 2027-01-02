import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Uniform2754.Small
open Finset
noncomputable section
set_option maxHeartbeats 2200000
section
def ConvexRow (f : ℕ → ℚ) (n : ℕ) : Prop :=
  ∀ i, i+2 ≤ n → f (i+1) + f (i+1) ≤ f i + f (i+2)

theorem chord {f : ℕ → ℚ} {n m w : ℕ} (cv : ConvexRow f n) (hw : w ≤ m) (hm : m ≤ n) :
    (m:ℚ)*f w ≤ ((m-w:ℕ):ℚ)*f 0 + (w:ℚ)*f m := by
  let g := fun i => f (i+1) - f i
  have diff : ∀ i j : ℕ, i ≤ j → j < n → g i ≤ g j := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hn
      apply (ih (by omega)).trans
      unfold g
      linarith [cv j (by omega)]
  have telescoping : ∀ a b, (∑ j ∈ range b, g (a+j)) = f (a+b) - f a := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ,ih]
      unfold g
      rw [← Nat.add_assoc]
      ring
  have order : ∑ i ∈ range w, ∑ _j ∈ range (m-w), g (0+i) ≤
               ∑ _i ∈ range w, ∑ j ∈ range (m-w), g (w+j) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simp only [mem_range] at hi hj
    exact diff _ _ (by omega) (by omega)
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_sum,telescoping] at order
  rw [Nat.cast_sub hw] at order ⊢
  simp only [zero_add,Nat.add_sub_of_le hw] at order
  linarith

-- Multiplying a selection polynomial by 1+cX, dualized against a price per degree.
def addOwner (c : ℚ) (f : ℕ → ℚ) (i : ℕ) := f i + c*f (i+1)
def many (c : ℚ) (n : ℕ) (f : ℕ → ℚ) := (addOwner c)^[n] f

theorem many_succ (c : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    many c (n+1) f = addOwner c (many c n f) := by
  simp only [many, Function.iterate_succ_apply']

theorem nonneg_many {c : ℚ} (hc : 0 ≤ c) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i)
    (n : ℕ) : ∀ i, 0 ≤ many c n f i := by
  induction n with
  | zero => simpa [many]
  | succ n ih =>
    intro i
    rw [many_succ,addOwner]
    exact add_nonneg (ih _) (mul_nonneg hc (ih _))

theorem commute (c d : ℚ) (f : ℕ → ℚ) :
    addOwner c (addOwner d f) = addOwner d (addOwner c f) := by
  funext i
  simp only [addOwner]
  ring

theorem move (c d : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    many c n (addOwner d f) = addOwner d (many c n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many_succ,ih,commute,many_succ]

/-- Fix the prices after selecting the fresh cohort. Replacing any two ordinary
owners by older owners contributes the nonnegative cross difference (b-a)^2. -/
theorem selection_convex {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    ConvexRow (fun w => many b w (many a (n-w) f) 0) n := by
  intro i hi
  let r := n-(i+2)
  have h0 : n-i=r+2 := by omega
  have h1 : n-(i+1)=r+1 := by omega
  have h2 : n-(i+2)=r := rfl
  dsimp only
  rw [h0,h1,h2,many_succ a (r+1),many_succ a r,move,move,many_succ b (i+1),many_succ b i,move]
  simp only [addOwner]
  have hp := mul_nonneg (sq_nonneg (b-a)) (nonneg_many hb (nonneg_many ha hf r) i 2)
  linarith only [hp]


theorem ConvexRow.add {n : ℕ} {f g : ℕ → ℚ}
    (h : ConvexRow f n) (e : ConvexRow g n) : ConvexRow (fun i => f i+g i) n := by
  intro i hi
  linarith [h i hi,e i hi]

theorem ConvexRow.affine {n : ℕ} (a b : ℚ) : ConvexRow (fun i => a+b*i) n := by
  intro i _
  push_cast
  linarith

theorem ConvexRow.mix {I : Type} (s : Finset I) (p : I → ℚ)
    (f : I → ℕ → ℚ) {n : ℕ} (hp : ∀ t ∈ s, 0 ≤ p t)
    (hf : ∀ t ∈ s, ConvexRow (f t) n) :
    ConvexRow (fun i => ∑ t ∈ s, p t * f t i) n := by
  intro i hi
  simp only [← sum_add_distrib,← mul_add]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hf t ht i hi) (hp t ht)

/-- Only two endpoint bounds need be stored. A term that has a special
first-slot rate when exactly one owner arrives is affine in the older count. -/
theorem endpoints {a b c d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m w : ℕ} (hw : w ≤ m) (hm : m ≤ n)
    {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) (lo hi : ℚ)
    (left : many b 0 (many a n f) 0 + c ≤ lo)
    (right : many b m (many a (n-m) f) 0 + (c+d*m) ≤ hi) :
    (m:ℚ) * (many b w (many a (n-w) f) 0 + (c+d*w)) ≤
      ((m-w:ℕ):ℚ)*lo + (w:ℚ)*hi := by
  have e := chord ((selection_convex ha hb n hf).add (ConvexRow.affine c d)) hw hm
  simp only [Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero] at e
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left left (by positivity))
    (mul_le_mul_of_nonneg_left right (by positivity)))

#print axioms endpoints

#print axioms chord
#print axioms selection_convex
end

def coeff (r : ℚ) (n j : ℕ) := (n.choose j : ℚ) * r^j

theorem expand (r : ℚ) (n : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    many r n f i = ∑ j ∈ range (n+1), coeff r n j * f (i+j) := by
  induction n generalizing i with
  | zero => simp [many,coeff]
  | succ n ih =>
    rw [many_succ,addOwner,ih,ih,mul_sum,sum_range_succ' _ (n+1)]
    conv_lhs => lhs; rw [sum_range_succ' _ n]
    conv_rhs => lhs; rw [sum_range_succ _ n]
    conv_lhs => rhs; rw [sum_range_succ _ n]
    simp only [coeff, Nat.choose_succ_succ,Nat.choose_succ_self, Nat.choose_self,
      Nat.choose_zero_right,Nat.cast_add,Nat.cast_one,pow_zero,pow_succ,
      Nat.add_zero,zero_add,one_mul, Nat.add_assoc, Nat.add_comm 1]
    have eq : ∀ j, (↑(n.choose j) + ↑(n.choose j.succ) : ℚ) * (r^j*r) * f (i+(j+1)) =
        ↑(n.choose (j+1)) * (r^j*r) * f (i+(j+1)) +
        r * (↑(n.choose j) * r^j * f (i+(j+1))) := by intro j; ring
    simp only [eq,sum_add_distrib]
    ring

def selected (a b : ℚ) (n w : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (w+1), ∑ j ∈ range (n-w+1), coeff b w i * coeff a (n-w) j * f (i+j)

theorem selected_eq (a b : ℚ) (n w : ℕ) (f : ℕ → ℚ) :
    selected a b n w f = many b w (many a (n-w) f) 0 := by
  simp only [selected, expand, zero_add, mul_sum, mul_assoc]

theorem selected_convex {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    ConvexRow (fun w => selected a b n w f) n := by
  simp only [selected_eq]
  exact selection_convex ha hb n hf

theorem overflow_convex {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {n m h : ℕ} (fit : h+m ≤ n) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i) :
    ConvexRow (fun w => selected a b n (h+w) f) m := by
  intro i hi
  simpa only [Nat.add_assoc] using selected_convex ha hb n hf (h+i) (by omega)

#print axioms overflow_convex
end
end Uniform2754.Small
