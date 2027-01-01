import SignLogOwnerCell2752

/-! Quarter intervals and site ranks. See SignLogOwnerPorts2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def Atom.start : Atom → ℕ
  | .ring r i _ _ _ _ => if r.val = 1 then i.val else 2*i.val
  | .tip o _ _ => 4*o.val
  | .merge h j _ _ => j.val * 2^(h.val+3)

def Atom.rank : Atom → ℕ
  | .ring r _ d _ _ _ => if r.val = 1 then 7-d.val else 15-d.val
  | .tip .. => 16
  | .merge h _ _ _ => 17+h.val

structure Named (P : Type) (i n rank : ℕ) where
  run : P ↪ Atom
  span : ∀ x, i ≤ (run x).start ∧ (run x).start < i+n
  bound : ∀ x, (run x).rank ≤ rank

variable {A B : Type} {i n r : ℕ}

def either (a : A ↪ Atom) (b : B ↪ Atom) (disj : ∀ x y, a x ≠ b y) : (A ⊕ B) ↪ Atom where
  toFun := Sum.elim a b
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (disj x y h).elim
    · exact (disj y x h.symm).elim
    · exact congrArg Sum.inr (b.injective h)

def Named.glue (a : Named A i n r) (b : Named B (i+n) n r) :
    Named (A ⊕ B) i (n+n) r where
  run := either a.run b.run (fun x y e => by
    have l := (a.span x).2
    have k := (b.span y).1
    rw [e] at l
    omega)
  span := by
    rintro (x|y)
    · change i ≤ (a.run x).start ∧ (a.run x).start < _
      have := a.span x
      omega
    · change i ≤ (b.run y).start ∧ (b.run y).start < _
      have := b.span y
      omega
  bound := by
    rintro (x|y)
    · exact a.bound x
    · exact b.bound y

def Named.addSite (a : Named A i n r) (pos : 0 < n) (b : B ↪ Atom)
    (base : ∀ y, (b y).start = i) (rank : ∀ y, (b y).rank = r+1) :
    Named (A ⊕ B) i n (r+1) where
  run := either a.run b (fun x y e => by
    have h := a.bound x
    rw [e,rank] at h
    omega)
  span := by
    rintro (x|y)
    · exact a.span x
    · change i ≤ (b y).start ∧ (b y).start < _
      rw [base]
      omega
  bound := by
    rintro (x|y)
    · exact Nat.le_succ_of_le (a.bound x)
    · exact Nat.le_of_eq (rank y)

abbrev Seven (P : Type) :=
  ((((((P ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint) ⊕ Endpoint

abbrev PairSite (P V : Type) := (P ⊕ P) ⊕ (V × V)

def unarySite (row : Fin 2) (site : Fin 256) (d : Fin 8) : Endpoint ↪ Atom :=
  ⟨fun x => .ring row site d 0 x 0,by intro x y h; cases h; rfl⟩

def Named.finish (row : Fin 2) (site : Fin 256)
    (base : (if row.val = 1 then site.val else 2*site.val) = i)
    (rank : (if row.val = 1 then 0 else 8) = r)
    (a : Named A i n r) (pos : 0 < n) : Named (Seven A) i n (r+7) :=
  let next {P : Type} (j : ℕ) (lt : j < 7) (x : Named P i n (r+j)) :=
    x.addSite pos (unarySite row site ⟨6-j,by omega⟩) (fun _ => base)
      (by
        intro y
        change (if row.val = 1 then 7-(6-j) else 15-(6-j)) = r+j+1
        split <;> split at rank <;> omega)
  next 6 (by decide) (next 5 (by decide) (next 4 (by decide) (next 3 (by decide)
    (next 2 (by decide) (next 1 (by decide) (next 0 (by decide) a))))))
#print axioms either
#print axioms Named.glue
#print axioms Named.addSite
#print axioms unarySite
#print axioms Named.finish
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
