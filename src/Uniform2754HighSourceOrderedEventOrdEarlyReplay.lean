/-! Pointwise operations for replaying positive elimination. The input
trees need no sorting or uniqueness invariant. Exhausting the depth
budget replaces each operand by its largest leaf. -/
namespace Uniform2754.EarlyReplay

inductive Digit where
  | low | mid | high

abbrev Env := Nat → Digit

inductive Table where
  | val (n : Nat)
  | node (i : Nat) (a b c : Table)

namespace Table
open Digit

def read (u : Env) : Table → Nat
  | val n => n
  | node i a b c =>
    match u i with
    | low => read u a
    | mid => read u b
    | high => read u c

def cap : Table → Nat
  | val n => n
  | node _ a b c => max (cap a) (max (cap b) (cap c))

theorem read_le_cap (u : Env) (f : Table) : read u f ≤ cap f := by
  induction f with
  | val => exact Nat.le_refl _
  | node i a b c ha hb hc =>
    simp only [read, cap]
    cases u i
    · exact Nat.le_trans ha (Nat.le_max_left _ _)
    · exact Nat.le_trans hb (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans hc (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

def child (i : Nat) (d : Digit) : Table → Table
  | val n => val n
  | node j a b c =>
    if i == j then match d with
      | low => a
      | mid => b
      | high => c
    else node j a b c

theorem read_child (u : Env) (i : Nat) (f : Table) :
    read u (child i (u i) f) = read u f := by
  cases f with
  | val => rfl
  | node j a b c =>
    by_cases h : i = j
    · subst j
      simp only [child, beq_self_eq_true, if_true, read]
      cases u i <;> rfl
    · simp [child, h]

def pivot : Table → Table → Nat
  | node i .., node j .. => min i j
  | node i .., _ => i
  | _, node j .. => j
  | _, _ => 0

def mix (op : Nat → Nat → Nat) (absorbs : Bool) : Nat → Table → Table → Table
  | 0, a, b => val (op (cap a) (cap b))
  | _+1, val 0, b => if absorbs then val 0 else b
  | _+1, a, val 0 => if absorbs then val 0 else a
  | _+1, val x, val y => val (op x y)
  | n+1, a, b =>
    let i := pivot a b
    let next := fun d => mix op absorbs n (child i d a) (child i d b)
    node i (next low) (next mid) (next high)

def Increasing (op : Nat → Nat → Nat) : Prop :=
  ∀ {a b c d}, a ≤ b → c ≤ d → op a c ≤ op b d

structure ZeroRule (op : Nat → Nat → Nat) (absorbs : Bool) : Prop where
  left : ∀ x, op 0 x = if absorbs then 0 else x
  right : ∀ x, op x 0 = if absorbs then 0 else x

theorem read_mix {op : Nat → Nat → Nat} {absorbs : Bool} (ho : Increasing op)
    (hz : ZeroRule op absorbs)
    (u : Env) (n : Nat) (a b : Table) :
    op (read u a) (read u b) ≤ read u (mix op absorbs n a b) := by
  induction n generalizing a b with
  | zero => exact ho (read_le_cap u a) (read_le_cap u b)
  | succ n ih =>
    by_cases ha : a = val 0
    · subst a
      rw [mix, read, hz.left]
      cases absorbs <;> exact Nat.le_refl _
    by_cases hb : b = val 0
    · subst b
      rw [mix.eq_def]
      cases a with
      | val x =>
        cases x
        · exact False.elim (ha rfl)
        · simp [read, hz.right]
          cases absorbs <;> exact Nat.le_refl _
      | node i l m r =>
        rw [show read u (val 0) = 0 from rfl, hz.right]
        cases absorbs <;> exact Nat.le_refl _
    let i := pivot a b
    have h := ih (child i (u i) a) (child i (u i) b)
    rw [read_child, read_child] at h
    by_cases hv : ∃ x y, a = val x ∧ b = val y
    · obtain ⟨x,y,rfl,rfl⟩ := hv
      cases x <;> cases y <;> first | exact Nat.le_refl _ | exact False.elim (ha rfl) | exact False.elim (hb rfl)
    have hm : mix op absorbs (n+1) a b = node i
        (mix op absorbs n (child i low a) (child i low b))
        (mix op absorbs n (child i mid a) (child i mid b))
        (mix op absorbs n (child i high a) (child i high b)) := by
      unfold i
      cases a with
      | val x =>
        cases x <;> cases b <;> first | rfl | exact False.elim (ha rfl) | simp at hv
      | node =>
        cases b with
        | val y => cases y <;> first | rfl | simp at hb
        | node => rfl
    rw [hm, read]
    cases e : u i <;> rw [e] at h <;> exact h

def fixAt (i : Nat) (d : Digit) : Table → Table
  | val x => val x
  | node j a b c =>
    if i == j then match d with
      | low => fixAt i d a
      | mid => fixAt i d b
      | high => fixAt i d c
    else node j (fixAt i d a) (fixAt i d b) (fixAt i d c)

def setAt (u : Env) (i : Nat) (d : Digit) : Env :=
  fun j => if i == j then d else u j

theorem read_fixAt (u : Env) (i : Nat) (d : Digit) (a : Table) :
    read u (fixAt i d a) = read (setAt u i d) a := by
  induction a with
  | val => rfl
  | node j a b c ha hb hc =>
    rw [fixAt.eq_def, read]
    by_cases h : i = j
    · subst j
      cases d <;> simp [setAt, ha, hb, hc]
    · simp only [setAt, show (i == j) = false from beq_eq_false_iff_ne.mpr h,
        Bool.false_eq_true, if_false, read]
      cases u j <;> assumption

def rounded (s x y : Nat) : Nat := (x*y+(s-1))/s

theorem rounded_increasing (s : Nat) : Increasing (rounded s) :=
  fun h k => Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul h k) _)

theorem rounded_zero {s : Nat} (hs : 0 < s) : ZeroRule (rounded s) true := by
  have h : (s-1)/s = 0 := Nat.div_eq_of_lt (by omega)
  constructor <;> intro x <;> simp [rounded, h]

theorem rounded_upper {s : Nat} (hs : 0 < s) (x y : Nat) :
    x*y ≤ s * rounded s x y := by
  have h := Nat.mod_add_div (x*y+(s-1)) s
  have hl := Nat.mod_lt (x*y+(s-1)) hs
  unfold rounded
  omega

def sumAt (n i : Nat) (ternary : Bool) (f : Table) : Table :=
  let ab := mix Nat.add false n (fixAt i low f) (fixAt i mid f)
  if ternary then mix Nat.add false n ab (fixAt i high f) else ab

def marginal (i : Nat) (ternary : Bool) (f : Env → Nat) (u : Env) : Nat :=
  let ab := f (setAt u i low) + f (setAt u i mid)
  if ternary then ab + f (setAt u i high) else ab

theorem read_sumAt (n i : Nat) (ternary : Bool) (f : Table) (u : Env) :
    marginal i ternary (fun v => read v f) u ≤ read u (sumAt n i ternary f) := by
  have hadd : Increasing Nat.add := fun h k => Nat.add_le_add h k
  have hz : ZeroRule Nat.add false := ⟨Nat.zero_add, Nat.add_zero⟩
  have hab := read_mix hadd hz u n (fixAt i low f) (fixAt i mid f)
  rw [read_fixAt, read_fixAt] at hab
  cases ternary
  · exact hab
  · exact Nat.le_trans (Nat.add_le_add hab (Nat.le_of_eq (read_fixAt u i high f).symm))
      (read_mix hadd hz u n _ _)

end Table

/-- A sum binds only its own subtree. A factor outside that subtree
must be independent of the variable when moving a sum inward. -/
inductive Expr where
  | input (f : Table)
  | join (a b : Expr)
  | total (i : Nat) (ternary : Bool) (a : Expr)

namespace Expr
open Table Digit

def degree : Expr → Nat
  | input _ => 0
  | join a b => degree a + degree b + 1
  | total _ _ a => degree a

def exactValue : Expr → Env → Nat
  | input f => fun u => read u f
  | join a b => fun u => exactValue a u * exactValue b u
  | total i t a => marginal i t (exactValue a)

def replay (s n : Nat) : Expr → Table
  | input f => f
  | join a b => mix (rounded s) true n (replay s n a) (replay s n b)
  | total i t a => sumAt n i t (replay s n a)

theorem sound {s : Nat} (hs : 0 < s) (n : Nat) (a : Expr) (u : Env) :
    exactValue a u ≤ s ^ degree a * read u (replay s n a) := by
  induction a generalizing u with
  | input f => simp [exactValue, degree, replay]
  | join a b ha hb =>
    rw [exactValue, degree, replay, Nat.pow_succ, Nat.pow_add, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul (ha u) (hb u)) ?_
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (rounded_upper hs _ _)
      (Nat.mul_le_mul_left _ (read_mix (rounded_increasing s) (rounded_zero hs) u n _ _)))
  | total i t a ha =>
    rw [exactValue, degree, replay]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (read_sumAt n i t _ u))
    cases t <;> simp only [marginal, Bool.false_eq_true, if_false, if_true, Nat.mul_add]
    · exact Nat.add_le_add (ha _) (ha _)
    · exact Nat.add_le_add (Nat.add_le_add (ha _) (ha _)) (ha _)

theorem checked {s : Nat} (hs : 0 < s) (n : Nat) (a : Expr) {v : Nat}
    (h : cap (replay s n a) ≤ v) (u : Env) : exactValue a u ≤ s ^ degree a * v :=
  Nat.le_trans (sound hs n a u) (Nat.mul_le_mul_left _ (Nat.le_trans (read_le_cap _ _) h))

#print axioms checked
end Expr
end Uniform2754.EarlyReplay
