import Alias29MarkRows
namespace Alias29.FastRows
structure Query where
  mark : Bool
  b : Nat
  s : Nat
  m : Nat
  k : Nat
  a : Nat
  c : Nat
deriving DecidableEq
def Query.index (q : Query) : Nat :=
  ((((((if q.mark then 1 else 0)*11+q.b)*5+q.s)*5+q.m)*7+q.k)*7+q.a)*7+q.c
def Query.compute (q : Query) : Int :=
  if q.mark then markValue q.b q.s q.m q.k q.a q.c base
  else code q.b q.s q.m q.k q.a q.c
inductive Cache
| entry (key : Query) (value : Int)
| fork (cut : Nat) (l r : Cache)
namespace Cache
def valid : Cache → Prop
  | entry k v => k.compute = v
  | fork _ l r => valid l ∧ valid r
def read : Cache → Query → Int
  | entry k v,q => if k=q then v else q.compute
  | fork c l r,q => if q.index < c then read l q else read r q
theorem correct (t : Cache) (h : t.valid) (q : Query) : t.read q = q.compute := by
  induction t with
  | entry k v =>
    rw [valid] at h
    rw [read]
    split
    · subst q; exact h.symm
    · rfl
  | fork c l r il ir =>
    rw [valid] at h
    rw [read,il h.1,ir h.2,ite_self]
#print axioms correct
end Cache
end Alias29.FastRows
