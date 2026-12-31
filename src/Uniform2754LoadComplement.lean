import Uniform2754LoadPrefix

namespace Alias29.Integer.Recover
open FastRows

-- The low triangle is removed after the original per-term ceilings.
theorem splitSumm (f g h : Nat → Nat) (b : Nat)
    (e : ∀ i, f i = g i + if i < b then h i else 0) (n : Nat) :
    summ f n = summ g n + summ h (min n b) := by
  induction n with
  | zero => simp [summ]
  | succ i ih =>
    rw [summ, summ, ih, e i]
    by_cases hi : i < b
    · rw [if_pos hi, Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi, summ]
      omega
    · rw [if_neg hi, Nat.min_eq_right (by omega : b ≤ i),
        Nat.min_eq_right (by omega : b ≤ i+1)]
      omega

def triangle (f : Nat → Nat → Nat) (n : Nat) :=
  summ (fun c => summ (f c) (n-c+1)) (n+1)

theorem triangle_split (f : Nat → Nat → Nat) (n : Nat) (hn : 7 ≤ n) :
    triangle f n =
      triangle (fun c a => if a+c < 7 then 0 else f c a) n +
      triangle f 6 := by
  let g := fun c a => if a+c < 7 then 0 else f c a
  have row (c : Nat) : summ (f c) (n-c+1) = summ (g c) (n-c+1) +
      if c < 7 then summ (f c) (6-c+1) else 0 := by
    have eqn (a : Nat) :
        f c a = g c a + if a < 7-c then f c a else 0 := by
      unfold g
      split <;> split <;> omega
    rw [splitSumm (f c) (g c) (f c) (7-c) eqn,
        Nat.min_eq_right (by omega : 7-c ≤ n-c+1)]
    by_cases small : c < 7
    · rw [if_pos small, show 7-c = 6-c+1 by omega]
    · rw [if_neg small, show 7-c = 0 by omega, summ]
  have h := splitSumm (fun c => summ (f c) (n-c+1))
    (fun c => summ (g c) (n-c+1)) (fun c => summ (f c) (6-c+1)) 7 row (n+1)
  rw [Nat.min_eq_right (by omega : 7 ≤ n+1)] at h
  exact h

def lowFee (q j k : Nat) (U : Nat → Nat) (c a : Nat) :=
  ceil (coef (pair 1^(q-k)) a c * plainTail (shape j) 0 k a c U)
    (2048^(a+c))

def residual (q j : Nat) (U W : Nat → Nat) (k : Nat) :=
  if q-k < 10 then rare 16 q j k U
  else W k - triangle (lowFee q j k U) 6

theorem residual_eq (q j : Nat) (hj : 3 ≤ j) (U : Nat → Nat) :
    residual q j U (fun k => broad 16 q j k U) =
      fun k => rare 16 q j k U := by
  funext k
  unfold residual
  split
  · rfl
  · have hs : start 16 j = 0 := by
      simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega]
    have hn : 7 ≤ q-k := by omega
    have h := triangle_split (lowFee q j k U) (q-k) hn
    have e := Nat.sub_eq_of_eq_add h
    simp [broad, rare, hs, blocked, Nat.not_lt.mpr hn]
    exact e

-- Only the state-independent part of busy changes. Keep the original edge clock.
def stepWith (R : Nat → Nat) (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let v := poly n y z ty tz (num u j) D
  let busy := R k*2^(3*tx+2*ty+tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := coef v a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    groupDebt j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (6-c) (min (n+z) (q-k-x-c))+1))
      (if s=4 then 1 else min 6 (q-k-x)+1)
  finish ⟨busy+t.flat,t.zero,t.many⟩
def atWith (R : Nat → Nat) (u q j : Nat) (U F : Nat → Nat) :=
  unfoldKey fun k x y z tx ty tz =>
  canon k fun k => canon x fun x => canon y fun y => canon z fun z =>
  canon tx fun tx => canon ty fun ty => canon tz fun tz =>
    stepWith R u q j k x y z tx ty tz U F

def accelerated (q j : Nat) (U F W : Nat → Nat) :=
  atWith (residual q j U W) 16 q j U F

theorem accelerate_eq (q j : Nat) (hj : 3 ≤ j) (U F : Nat → Nat)
    (z : Tree) (hw : Tree.test (fun k => broad 16 q j k U) z = true) :
    accelerated q j U F (Tree.read (fun k => broad 16 q j k U) z) =
      fastAt 16 q j U F := by
  unfold accelerated
  rw [Tree.ok _ _ hw, residual_eq q j hj] <;> rfl

theorem stageTest (q j : Nat) (hj : 3 ≤ j) (U F : Nat → Nat)
    (z : Tree) (hw : Tree.test (fun k => broad 16 q j k U) z = true)
    (t : Tree)
    (h : Tree.test (accelerated q j U F
      (Tree.read (fun k => broad 16 q j k U) z)) t = true) :
    Tree.test (fastAt 16 q j U F) t = true := by
  rw [accelerate_eq q j hj U F z hw] at h
  exact h

#print axioms stageTest
#print axioms splitSumm
#print axioms triangle_split
#print axioms residual_eq
#print axioms accelerate_eq
end Alias29.Integer.Recover
