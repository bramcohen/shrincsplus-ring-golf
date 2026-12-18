import Uniform2754ChainWarmProofTraceBooks

namespace WarmCore

abbrev Shape := Nat → Nat → Nat → Nat → Nat → Bool
abbrev Row := Nat → Nat
abbrev Sheet := Nat → Row
abbrev Cube := Nat → Sheet

def rowOK (f : Shape) (q n : Nat) (v : Row) :=
  (List.range (n+1)).all (fun t => f (v t) q (q-n) (n-t) t)

def allBefore {α : Type} (P : Nat → α → Prop) (k : Nat) (v : Nat → α) :=
  ∀ n, n < k → P n (v n)
def layerOK (f : Shape) (q : Nat) := allBefore (fun n row => rowOK f q n row = true) (q+1)
def cubeOK (f : Shape) := allBefore (layerOK f) 29

def put {α : Type} (k : Nat) (x : α) (v : Nat → α) : Nat → α := fun n =>
  if n=k then x else v n
theorem nilOK {α : Type} (P : Nat → α → Prop) (v : Nat → α) : allBefore P 0 v := by
  intro i h
  omega
theorem addOK {α : Type} {P : Nat → α → Prop} {k : Nat} {x : α} {v : Nat → α}
    (current : P k x) (prev : allBefore P k v) : allBefore P (k+1) (put k x v) := by
  intro n h
  unfold put
  split
  · subst n;exact current
  exact prev n (by omega)

theorem price {f : Shape} {v : Cube} (h : cubeOK f v)
    {q n t : Nat} (hq : q≤28) (hn : n≤q) (ht : t≤n) :
    f (v q n t) q (q-n) (n-t) t = true := by
  have hk := h q (by omega) n (by omega)
  simp only [rowOK,List.all_eq_true,List.mem_range] at hk
  exact hk t (by omega)

#print axioms price
