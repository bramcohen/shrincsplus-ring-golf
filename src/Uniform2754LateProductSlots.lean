import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! A bound on the triangular table for a batch of independent slots.
Only the triangle below the current number of remaining slots matters. -/
namespace Uniform2754.LateProduct

abbrev Table := ℕ → ℕ → ℚ

structure Slot where
  ratio : ℚ
  early : ℚ
  late : ℚ

def Slot.safe (p : Slot) : Prop := 0 ≤ p.ratio ∧ 0 ≤ p.early ∧ 0 ≤ p.late

def Slot.step (p : Slot) (f : Table) : Table := fun a b =>
  p.ratio * (f a b + p.early * f (a+1) b + p.late * f a (b+1))

def run : List Slot → Table → Table
  | [],f => f
  | p::ps,f => run ps (p.step f)

theorem run_append (xs ys : List Slot) (f : Table) :
    run (xs ++ ys) f = run ys (run xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => exact ih _

theorem commute (p q : Slot) (f : Table) :
    p.step (q.step f) = q.step (p.step f) := by
  funext a b
  unfold Slot.step
  ring

theorem perm {xs ys : List Slot} (h : xs.Perm ys) (f : Table) :
    run xs f = run ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons p _ ih => exact ih _
  | swap p q xs => simp only [run,commute p q]
  | trans _ _ ih jh => exact (ih f).trans (jh f)

def Under (d : ℕ) (f g : Table) := ∀ a b, a+b ≤ d → f a b ≤ g a b

theorem Under.step {d : ℕ} {f g : Table} (h : Under (d+1) f g)
    {p : Slot} (s : p.safe) : Under d (p.step f) (p.step g) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h a b (by omega))
      (mul_le_mul_of_nonneg_left (h (a+1) b (by omega)) s.2.1))
      (mul_le_mul_of_nonneg_left (h a (b+1) (by omega)) s.2.2)) s.1

/-- Row zero is the contracted rate table. Each subsequent row
dominates one more slot, for any of the ordinary kinds. -/
structure Rows (ok : Slot → Prop) (n : ℕ) (f : Table) (W : ℕ → Table) : Prop where
  start : Under n f (W 0)
  next : ∀ j < n, ∀ p, ok p → Under (n-(j+1)) (p.step (W j)) (W (j+1))

theorem Rows.bound {ok : Slot → Prop} {n : ℕ} {f : Table} {W : ℕ → Table}
    (cert : Rows ok n f W) (xs : List Slot) (len : xs.length ≤ n)
    (h : ∀ p ∈ xs, p.safe ∧ ok p) : Under (n-xs.length) (run xs f) (W xs.length) := by
  induction xs with
  | nil => exact cert.start
  | cons x xs ih =>
    simp only [List.length_cons] at len ⊢
    have move : (x::xs).Perm (xs ++ [x]) := show ([x] ++ xs).Perm (xs ++ [x]) from List.perm_append_comm
    rw [perm move,run_append,run,run]
    have sub := ih (by omega) (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hx := h x (by simp)
    rw [show n-xs.length=n-(xs.length+1)+1 by omega] at sub
    intro a b hab
    exact (sub.step hx.1 _ _ hab).trans (cert.next _ len _ hx.2 _ _ hab)

theorem Under.run_le {d : ℕ} {f g : Table} (h : Under d f g)
    (xs : List Slot) (len : xs.length ≤ d) (safe : ∀ p ∈ xs, p.safe) :
    Under (d-xs.length) (run xs f) (run xs g) := by
  induction xs generalizing d f g with
  | nil => exact h
  | cons p xs ih =>
    cases d with
    | zero => simp at len
    | succ d =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at len
      rw [List.length_cons,Nat.succ_sub_succ,run,run]
      exact ih (h.step (safe p (by simp))) len (fun q hq => safe q (List.mem_cons_of_mem _ hq))

/-- For each allowed list of exceptional slots, check only the final
entry of the triangle with that many slots left to process. -/
def Ends (allowed : List Slot → Prop) (n : ℕ) (W : ℕ → Table) (cap : ℚ) :=
  ∀ ys, allowed ys → ys.length ≤ n → run ys (W (n-ys.length)) 0 0 ≤ cap

theorem finish {ok : Slot → Prop} {n : ℕ} {f : Table} {W : ℕ → Table}
    {allowed : List Slot → Prop} {cap : ℚ}
    (cert : Rows ok n f W) (last : Ends allowed n W cap)
    {zs xs ys : List Slot} (arrange : zs.Perm (xs ++ ys))
    (len : xs.length + ys.length = n)
    (ordinary : ∀ p ∈ xs, p.safe ∧ ok p)
    (special : ∀ p ∈ ys, p.safe) (hAllow : allowed ys) :
    run zs f 0 0 ≤ cap := by
  rw [perm arrange,run_append]
  have upper := (cert.bound xs (by omega) ordinary).run_le ys (by omega) special
  refine (upper 0 0 (by omega)).trans ?_
  rw [show xs.length = n-ys.length by omega]
  exact last ys hAllow (by omega)

def stepRate (p : ℚ × ℚ) (f : Table) : Table :=
  fun a b => f a b + p.1 * f (a+1) b + p.2 * f a (b+1)

def eval : List (ℚ × ℚ) → Table → Table
  | [],f => f
  | p::ps,f => eval ps (stepRate p f)

def Slot.rates (p : Slot) := (p.early,p.late)

/-- The products of the ratios can be charged before or after the slot
sum. No sign assumption is needed for this identity. -/
theorem factor (xs : List Slot) (f : Table) (r : ℚ) :
    run xs (fun a b => r * f a b) =
    fun a b => ((xs.map Slot.ratio).prod * r) * eval (xs.map Slot.rates) f a b := by
  induction xs generalizing f r with
  | nil =>
    funext a b
    simp [run,eval]
  | cons p xs ih =>
    have eq : p.step (fun a b => r * f a b) =
        fun a b => (p.ratio*r) * stepRate p.rates f a b := by
      funext a b
      unfold Slot.step stepRate Slot.rates
      dsimp
      ring
    rw [run,eq,ih]
    funext a b
    simp only [List.map_cons,List.prod_cons,eval]
    ring

#print axioms finish
#print axioms factor
end Uniform2754.LateProduct
