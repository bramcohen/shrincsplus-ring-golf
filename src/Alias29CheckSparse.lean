import Alias29AdjustedTree

namespace Alias29.Integer.CheckSparse
set_option maxRecDepth 65000
set_option exponentiation.threshold 1400000

theorem canon_apply {α : Type} (v : Nat) (g : Nat → α) :
    FastRows.canon v g = g v := by
  cases v <;> rfl

def high (p w : Nat) := w + ((p * w) <<< (720 * 29))
def both (p w : Nat) := w + (((p * w) <<< 720) + ((p * w) <<< (720 * 29)))

theorem high_general (p w a b : Nat) :
    w + ((p*w) <<< (a*b)) = w * (1 + p * (2^a)^b) := by
  rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_add w, Nat.mul_one,
    ← Nat.mul_assoc w, Nat.mul_comm w p]

theorem both_general (p w a b : Nat) :
    w + (((p*w) <<< a) + ((p*w) <<< (a*b))) = w * (1 + p * (2^a + (2^a)^b)) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_add w,
    Nat.mul_one, ← Nat.mul_assoc w, Nat.mul_comm w p, Nat.mul_add (p*w)]

theorem high_eq (p w : Nat) : high p w = w * (1 + p * R ^ 29) :=
  high_general p w 720 29

theorem both_eq (p w : Nat) : both p w = w * pair p :=
  both_general p w 720 29

def roll (g : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => FastRows.canon (roll g w n) g

theorem roll_eq (g : Nat → Nat) (r : Nat) (h : ∀ v, g v = v * r) (w n : Nat) :
    roll g w n = w * r ^ n := by
  induction n with
  | zero => rw [roll, Nat.pow_zero, Nat.mul_one]
  | succ n ih => rw [roll, canon_apply, h, ih, Nat.pow_succ, Nat.mul_assoc]

def sparsePoly (n y z ty tz p D : Nat) :=
  let a := roll (high (D/2048)) 1 (y-ty)
  let b := roll (high (D/1024)) a ty
  let c := roll (both (D/2048)) b (z-tz)
  let d := roll (both (D/1024)) c tz
  FastRows.canon n (roll (both p) d)

theorem sparsePoly_eq (n y z ty tz p D : Nat) :
    sparsePoly n y z ty tz p D = poly n y z ty tz p D := by
  simp only [sparsePoly, canon_apply, roll_eq _ _ (both_eq _),
    roll_eq _ _ (high_eq _), Nat.one_mul, poly]

def sparseOne (n : Nat) := FastRows.canon n (roll (both 1) 1)

theorem sparseOne_eq (n : Nat) : sparseOne n = pair 1 ^ n := by
  rw [sparseOne, canon_apply, roll_eq _ _ (both_eq _), Nat.one_mul]

def sparseBroad (u q j k : Nat) (U : Nat → Nat) :=
  let s := start u j
  summ (fun c => summ (fun a =>
    if blocked s a c then 0 else
    ceil (coef (sparseOne (q-k)) a c * plainTail (shape j) s k a c U) (2048^(a+c)))
      (if s≥2 then 1 else q-k-c+1)) (if s=4 then 1 else q-k+1)

theorem sparseBroad_eq (u q j k : Nat) (U : Nat → Nat) :
    sparseBroad u q j k U = broad u q j k U := by
  simp only [sparseBroad, broad, sparseOne_eq]

theorem uniform_test (u q j : Nat) (U : Nat → Nat) (z : Tree)
    (h : z.test (fun k => sparseBroad u q j k U) = true) :
    z.test (fun k => broad u q j k U) = true := by
  simpa only [sparseBroad_eq] using h

def sparseRare (u q j k : Nat) (U : Nat → Nat) :=
  let s := start u j
  if q-k<7 then 0 else
  summ (fun c => summ (fun a =>
    if a+c<7 ∨ blocked s a c then 0 else
    ceil (coef (sparseOne (q-k)) a c * plainTail (shape j) s k a c U) (2048^(a+c)))
      (if s≥2 then 1 else q-k-c+1)) (if s=4 then 1 else q-k+1)
def sparseStep (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let v := sparsePoly n y z ty tz (num u j) D
  let busy := sparseRare u q j k U*2^(3*tx+2*ty+tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := coef v a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    groupDebt j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (6-c) (min (n+z) (q-k-x-c))+1))
      (if s=4 then 1 else min 6 (q-k-x)+1)
  finish ⟨busy+t.flat,t.zero,t.many⟩

theorem sparseRare_eq (u q j k : Nat) (U : Nat → Nat) :
    sparseRare u q j k U = rare u q j k U := by
  simp only [sparseRare, rare, sparseOne_eq]

theorem sparseStep_eq (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :
    sparseStep u q j k x y z tx ty tz U F = fastStep u q j k x y z tx ty tz U F := by
  simp only [sparseStep, fastStep, sparsePoly_eq, sparseRare_eq]

open FastRows in
def rapid (u q d : Nat) (U F : Nat → Nat) :=
  unfoldKey fun k x y z tx ty tz =>
  canon k fun k => canon x fun x => canon y fun y => canon z fun z =>
  canon tx fun tx => canon ty fun ty => canon tz fun tz =>
    sparseStep (firstWidth u (10-d)) q (10-d) k x y z tx ty tz (memo U) (memo F)

theorem rapid_eq (u q d : Nat) (U F : Nat → Nat) :
    rapid u q d U F = uncached u q d U F := by
  simp only [rapid, uncached, fastAt, sparseStep_eq]

theorem certify (u q d : Nat) (U F : Nat → Nat) (t : Tree)
    (h : t.test (rapid u q d U F) = true) :
    t.test (uncached u q d U F) = true := by
  rw [rapid_eq] at h
  exact h

theorem takeLeft {f : Nat → Nat} {t : Tree} (h : t.test f = true) :
    t.left.test f = true := by
  cases t with
  | leaf => exact h
  | split => rw [Tree.test, Bool.and_eq_true] at h; exact h.1

theorem takeRight {f : Nat → Nat} {t : Tree} (h : t.test f = true) :
    t.right.test f = true := by
  cases t with
  | leaf => exact h
  | split => rw [Tree.test, Bool.and_eq_true] at h; exact h.2

#print axioms canon_apply
#print axioms high_general
#print axioms both_general
#print axioms high_eq
#print axioms both_eq
#print axioms roll_eq
#print axioms sparsePoly_eq
#print axioms sparseOne_eq
#print axioms sparseBroad_eq
#print axioms uniform_test
#print axioms sparseRare_eq
#print axioms sparseStep_eq
#print axioms rapid_eq
#print axioms certify
#print axioms takeLeft
#print axioms takeRight
end Alias29.Integer.CheckSparse
