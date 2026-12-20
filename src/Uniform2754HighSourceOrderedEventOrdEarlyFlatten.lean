import Uniform2754HighSourceOrderedEventOrdEarlyCheckpoint

/-! A local independence test for flattening an elimination expression.
The schedule lists the bound indices in postorder. Each sibling must
be independent of the other sibling's bound indices. -/
namespace Uniform2754.EarlyReplay
open Table Digit

def Table.bits : Table → Nat
  | .val _ => 0
  | .node i a b c => 2^i ||| a.bits ||| b.bits ||| c.bits

theorem Table.bits_fresh (a : Table) (i : Nat) (h : a.bits.testBit i = false) :
    a.fresh i = true := by
  induction a with
  | val => rfl
  | node j a b c ha hb hc =>
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨hne, h1⟩, h2⟩, h3⟩ := h
    simp [fresh, Ne.symm hne, ha h1, hb h2, hc h3]

namespace Expr

def leaves : Expr → List Expr
  | input f => [input f]
  | join a b => leaves a ++ leaves b
  | total _ _ a => leaves a

def post : Expr → Schedule
  | input _ => []
  | join a b => post a ++ post b
  | total i t a => post a ++ [(i,t)]

def used : Expr → Nat
  | input f => f.bits
  | join a b => used a ||| used b
  | total _ _ a => used a

def boundBits : Expr → Nat
  | input _ => 0
  | join a b => boundBits a ||| boundBits b
  | total i _ a => 2^i ||| boundBits a

def valid : Expr → Bool
  | input _ => true
  | join a b => valid a && valid b &&
    (boundBits a &&& used b == 0) && (boundBits b &&& used a == 0)
  | total _ _ a => valid a

theorem used_fresh (a : Expr) (i : Nat) (h : a.used.testBit i = false) :
    a.fresh i = true := by
  induction a with
  | input f => exact bits_fresh f i h
  | join a b ha hb =>
    simp only [used, Nat.testBit_or, Bool.or_eq_false_iff] at h
    simp [fresh, ha h.1, hb h.2]
  | total j t a ha => simp [fresh, ha h]

def flat (a : Expr) (u : Env) := weight u a.leaves

theorem flat_fresh (a : Expr) (i : Nat) (h : a.used.testBit i = false)
    (u : Env) (d : Digit) : flat a (setAt u i d) = flat a u := by
  induction a with
  | input f =>
    simp only [flat, leaves, weight, exactValue, fresh_read _ _ _ _ (bits_fresh _ _ h)]
  | join a b ha hb =>
    simp only [used, Nat.testBit_or, Bool.or_eq_false_iff] at h
    unfold flat at *
    rw [leaves, weight_append, weight_append, ha h.1, hb h.2]
  | total _ _ _ ha => exact ha h

theorem post_bit (a : Expr) (p : Nat × Bool) (h : p ∈ post a) :
    a.boundBits.testBit p.1 = true := by
  induction a with
  | input f => cases h
  | join a b ha hb =>
    rw [boundBits, Nat.testBit_or]
    rcases List.mem_append.mp h with h | h
    · simp [ha h]
    · simp [hb h]
  | total i t a ha =>
    rw [boundBits, Nat.testBit_or]
    rcases List.mem_append.mp h with h | h
    · simp [ha h]
    · have he := List.mem_singleton.mp h
      simp [he]

theorem integrate_append (l r : Schedule) (f : Env → Nat) :
    integrate (l ++ r) f = integrate r (integrate l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    rw [List.cons_append, integrate, integrate, ih]

theorem out_right (l : Schedule) (f g : Env → Nat)
    (h : ∀ p ∈ l, ∀ u d, g (setAt u p.1 d) = g u) :
    integrate l (fun u => f u * g u) = fun u => integrate l f u * g u := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    have hf := h (i,t) (List.mem_cons_self ..)
    rw [integrate, integrate]
    have e : marginal i t (fun u => f u * g u) = fun u => marginal i t f u * g u := by
      funext u
      cases t <;> simp [marginal,hf,Nat.add_mul]
    rw [e]
    exact ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem independent (a b : Expr) (h : a.boundBits &&& b.used = 0)
    (p : Nat × Bool) (hp : p ∈ a.post) : b.used.testBit p.1 = false := by
  have he := congrArg (fun n : Nat => n.testBit p.1) h
  simpa [Nat.testBit_and, post_bit a p hp] using he

theorem flatten (a : Expr) (h : a.valid) :
    integrate a.post a.flat = a.exactValue := by
  induction a with
  | input f =>
    funext u
    simp [flat, leaves, weight, post, integrate]
  | join a b ha hb =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    have e : flat (join a b) = fun u => flat a u * flat b u := by
      funext u
      simp [flat, leaves, weight_append]
    rw [post, integrate_append, e,
      out_right _ _ _ (fun p hp => flat_fresh b _ (independent a b h3 p hp)),
      ha h1, show (fun u => exactValue a u * flat b u) = (fun u => flat b u * exactValue a u)
        from funext fun u => Nat.mul_comm _ _,
      out_right _ _ _ (fun p hp u d => fresh_exact _ d a
        (used_fresh _ _ (independent b a h4 p hp)) u), hb h2]
    funext u
    exact Nat.mul_comm _ _
  | total i t a ha =>
    rw [post, integrate_append, show flat (total i t a) = flat a from rfl, ha h]
    rfl

theorem flat_bound (a : Expr) (h : a.valid) {s : Nat} {x : Table} (hc : Bound s a x)
    (u : Env) : integrate a.post a.flat u ≤ s ^ a.degree * x.cap := by
  rw [flatten a h]
  exact Nat.le_trans (hc u) (Nat.mul_le_mul_left _ (read_le_cap _ _))

theorem flat_budget (a : Expr) (h : a.valid) {s : Nat} {x : Table} (hc : Bound s a x)
    (ht : 1002 * x.cap ≤ 1004 * s) (u : Env) :
    1002 * integrate a.post a.flat u ≤ 1004 * s ^ (a.degree + 1) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (flat_bound a h hc u)) ?_
  rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_left_comm 1004]
  exact Nat.mul_le_mul_left _ ht

#print axioms flat_budget
end Expr
end Uniform2754.EarlyReplay
