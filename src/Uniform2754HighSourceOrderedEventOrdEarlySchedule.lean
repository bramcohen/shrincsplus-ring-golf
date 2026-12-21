import Uniform2754HighSourceOrderedEventOrdEarlyReplay

/-! Pull factors independent of a coordinate out of its marginal. This
turns an arbitrary flat network into the nested input for replay. -/
namespace Uniform2754.EarlyReplay
open Table Digit

def Table.fresh (i : Nat) : Table → Bool
  | val _ => true
  | node j a b c => i != j && fresh i a && fresh i b && fresh i c

theorem Table.fresh_read (u : Env) (i : Nat) (d : Digit) (a : Table)
    (h : a.fresh i) : read (setAt u i d) a = read u a := by
  induction a with
  | val => rfl
  | node j a b c ha hb hc =>
    simp only [fresh, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨hne, h1⟩, h2⟩, h3⟩ := h
    have e : setAt u i d j = u j := by simp [setAt, hne]
    simp only [read, e, ha h1, hb h2, hc h3]

theorem setAt_comm (u : Env) {i j : Nat} (h : i ≠ j) (d e : Digit) :
    setAt (setAt u i d) j e = setAt (setAt u j e) i d := by
  funext k
  by_cases hk : i = k
  · subst k
    simp [setAt, Ne.symm h]
  · simp [setAt, hk]

namespace Expr

def fresh (i : Nat) : Expr → Bool
  | input a => a.fresh i
  | join a b => fresh i a && fresh i b
  | total j _ a => i == j || fresh i a

theorem fresh_exact (i : Nat) (d : Digit) (a : Expr) (h : a.fresh i) (u : Env) :
    a.exactValue (setAt u i d) = a.exactValue u := by
  induction a generalizing u with
  | input a => exact fresh_read u i d a h
  | join a b ha hb =>
    simp only [fresh, Bool.and_eq_true] at h
    simp only [exactValue, ha h.1, hb h.2]
  | total j t a ha =>
    have e (k : Digit) : a.exactValue (setAt (setAt u i d) j k) =
        a.exactValue (setAt u j k) := by
      by_cases he : i = j
      · subst j
        apply congrArg
        funext l
        by_cases hl : i = l <;> simp [setAt, hl]
      · rw [setAt_comm u he]
        exact ha (by simpa [fresh, he] using h) _
    simp only [exactValue, marginal, e]

def weight (u : Env) : List Expr → Nat
  | [] => 1
  | a :: l => a.exactValue u * weight u l

theorem weight_append (u : Env) (l r : List Expr) :
    weight u (l ++ r) = weight u l * weight u r := by
  induction l with
  | nil => simp [weight]
  | cons a l ih => simp [weight, ih, Nat.mul_assoc]

def combine : List Expr → Expr
  | [] => input (val 1)
  | a :: l => l.foldl join a

theorem combine_exact (u : Env) (l : List Expr) :
    (combine l).exactValue u = weight u l := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [combine, weight]
    induction l generalizing a with
    | nil => simp [weight]
    | cons b l ih => rw [List.foldl_cons, ih, exactValue, weight, Nat.mul_assoc]

theorem split_weight (u : Env) (l : List Expr) (p : Expr → Bool) :
    weight u l = weight u (l.filter p) * weight u (l.filter fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [List.filter, h, weight, ih, Nat.mul_assoc, Nat.mul_left_comm]

theorem weight_fresh (u : Env) (i : Nat) (d : Digit) (l : List Expr) :
    weight (setAt u i d) (l.filter (fresh i)) = weight u (l.filter (fresh i)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : fresh i a
    · simp [List.filter, h, ih]
    · simp [List.filter, h, weight, ih, fresh_exact i d a h]

def step (i : Nat) (t : Bool) (l : List Expr) : List Expr :=
  l.filter (fresh i) ++ [total i t (combine (l.filter fun a => !fresh i a))]

theorem step_exact (u : Env) (i : Nat) (t : Bool) (l : List Expr) :
    weight u (step i t l) = marginal i t (fun v => weight v l) u := by
  have h (d : Digit) : weight (setAt u i d) l =
      weight u (l.filter (fresh i)) *
        weight (setAt u i d) (l.filter fun a => !fresh i a) := by
    rw [split_weight (setAt u i d) l (fresh i), weight_fresh]
  cases t <;> simp [step, weight_append, weight, exactValue, marginal, combine_exact, h, Nat.mul_add]

abbrev Schedule := List (Nat × Bool)

def nest : Schedule → List Expr → Expr
  | [], l => combine l
  | (i,t) :: rest, l => nest rest (step i t l)

def integrate : Schedule → (Env → Nat) → Env → Nat
  | [], f => f
  | (i,t) :: rest, f => integrate rest (marginal i t f)

theorem nest_exact (s : Schedule) (l : List Expr) (u : Env) :
    (nest s l).exactValue u = integrate s (fun v => weight v l) u := by
  induction s generalizing l with
  | nil => exact combine_exact u l
  | cons p s ih =>
    obtain ⟨i,t⟩ := p
    rw [nest, ih, integrate]
    rw [show (fun v => weight v (step i t l)) = marginal i t (fun v => weight v l)
      from funext fun v => step_exact v i t l]

theorem network_checked {s : Nat} (hs : 0 < s) (n : Nat) (order : Schedule)
    (l : List Expr) {v : Nat} (h : cap (replay s n (nest order l)) ≤ v) (u : Env) :
    integrate order (fun w => weight w l) u ≤ s ^ degree (nest order l) * v := by
  rw [← nest_exact]
  exact checked hs n _ h u

#print axioms network_checked
end Expr
end Uniform2754.EarlyReplay
