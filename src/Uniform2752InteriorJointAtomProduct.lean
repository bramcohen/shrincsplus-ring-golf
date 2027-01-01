import Uniform2752InteriorJointTrim

/-! JointAtomProduct2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def combine (x y : Atom) : Atom :=
  (⟨x.1.val &&& y.1.val, Nat.and_lt_two_pow (n := 4) _ y.1.isLt⟩,
    x.2.1 + y.2.1, x.2.2 * y.2.2)
def cross (xs ys : List Atom) := xs.flatMap fun x => ys.map (combine x)
def evalAt (B i : Nat) (xs : List Atom) := mass (emit B xs) 0 i

private theorem both (i j k : Nat) :
    i &&& (j &&& k) = i ↔ i &&& j = i ∧ i &&& k = i := by
  constructor
  · intro h
    constructor
    · calc
        _ = (i &&& (j &&& k)) &&& j := by rw [h]
        _ = i := by rw [Nat.and_assoc, Nat.and_comm j k, Nat.and_assoc, Nat.and_self,
          Nat.and_comm k j, h]
    · calc
        _ = (i &&& (j &&& k)) &&& k := by rw [h]
        _ = i := by rw [Nat.and_assoc, Nat.and_assoc, Nat.and_self, h]
  · rintro ⟨a,b⟩
    rw [← Nat.and_assoc, a, b]

private theorem hitBoth (i j k : Nat) :
    hit (j &&& k) 0 i = hit j 0 i * hit k 0 i := by
  by_cases a : i &&& j = i <;> by_cases b : i &&& k = i <;> simp [hit,both,a,b]

private theorem crossSum (f : Atom → Nat) (hf : ∀ x y, f (combine x y) = f x * f y)
    (xs ys : List Atom) :
    ((cross xs ys).map f).sum = (xs.map f).sum * (ys.map f).sum := by
  have row (x : Atom) : ((ys.map (combine x)).map f).sum = f x * (ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, hf, ih, Nat.mul_add]
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    have e : cross (x :: xs) ys = ys.map (combine x) ++ cross xs ys := by simp [cross]
    rw [e, List.map_append, List.sum_append, row, ih, List.map_cons, List.sum_cons, Nat.add_mul]

theorem crossWeight (xs ys : List Atom) :
    weight (cross xs ys) = weight xs * weight ys :=
  crossSum (fun x => x.2.2) (fun _ _ => rfl) xs ys

theorem crossEval (xs ys : List Atom) (B i : Nat) :
    evalAt B i (cross xs ys) = evalAt B i xs * evalAt B i ys := by
  simp only [evalAt,mass,emit,List.map_map]
  apply crossSum
  intro x y
  simp only [Function.comp_apply,combine,hitBoth,Nat.pow_add]
  ac_rfl

def copies (xs : List Atom) : Nat → List Atom
  | 0 => [(15,0,1)]
  | n+1 => cross (copies xs n) xs

theorem copiesWeight (xs : List Atom) (n : Nat) :
    weight (copies xs n) = weight xs ^ n := by
  induction n with
  | zero => simp [copies,weight]
  | succ n ih => rw [copies,crossWeight,ih,Nat.pow_succ]

theorem copiesEval (xs : List Atom) (B i n : Nat) (hi : i < 16) :
    evalAt B i (copies xs n) = evalAt B i xs ^ n := by
  induction n with
  | zero =>
    have h : hit 15 0 i = 1 := (by decide : ∀ j : Fin 16, hit 15 0 j.val = 1) ⟨i,hi⟩
    simp [copies,evalAt,mass,emit]
    exact h
  | succ n ih => rw [copies,crossEval,ih,Nat.pow_succ]
#print axioms crossWeight
#print axioms crossEval
#print axioms copiesWeight
#print axioms copiesEval
end Uniform2752InteriorBandCore.Exact
