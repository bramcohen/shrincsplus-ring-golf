import Uniform2754Suffix

/-! Shrink2752.md, S with no added traversal certificate. -/
namespace Alias29.Integer.Recover.EarlyReuse
set_option autoImplicit false
def filtered (m : Nat) (t : Tree) (f : Nat → Nat) (k : Nat) :=
  if k < m then t.read f k else f k

theorem filtered_eq (m : Nat) (t : Tree) (f : Nat → Nat) (h : t.test f = true) :
    filtered m t f = f := by
  funext k
  unfold filtered
  rw [Tree.ok f t h, ite_self]

#print axioms filtered_eq

theorem transport {u q d : Nat} {f g : Nat → Nat} {t : Tree}
    (hd : d ≤ 3) (hf : f = phase u q d) (hg : g = Integer.phase u q d)
    (ht : t.test g = true) :
    filtered (2^(23-d)) t f = f := by
  apply filtered_eq
  have e : f = g := hf.trans ((lastThree u q d hd).trans hg.symm)
  rw [e]
  exact ht

#print axioms transport
end Alias29.Integer.Recover.EarlyReuse
