import Uniform2754CallsCell

/-! The height is the number of merges above a private owner.
Every merge has an address family disjoint from all its descendants. -/
namespace Uniform2754.Calls.Wire
set_option maxHeartbeats 300000
set_option exponentiation.threshold 600

inductive At (p : Place) : ℕ → ℕ → Cell → Prop where
  | base {o k} : privateAt p o k → At p 0 o.val k
  | join {h i k} : upperAt p (.merge h i) k → At p (h.val+1) i.val k

def below (p : Place) (h i : ℕ) (k : Cell) :=
  ∃ d j, At p d j k ∧ d ≤ h ∧ j / 2^(h-d) = i

variable {p q : Place} {k : Cell} {h i d j : ℕ}

theorem At.unique (a : At p h i k) (b : At q d j k) : p = q ∧ h = d ∧ i = j := by
  cases a with
  | base a =>
    cases b with
    | base b =>
      obtain ⟨rfl,rfl⟩ := private_distinct a b
      exact ⟨rfl,rfl,rfl⟩
    | join b => exact (distinct a b).elim
  | join a =>
    cases b with
    | base b => exact (distinct b a).elim
    | join b =>
      obtain ⟨rfl,e⟩ := upper_distinct a b
      cases e
      exact ⟨rfl,rfl,rfl⟩

theorem At.inside (a : At p h i k) : below p h i k :=
  ⟨h,i,a,le_rfl,by simp⟩

theorem below_offer (a : below p h i k) (b : upperAt q .offer k) : False := by
  obtain ⟨_,_,t,_⟩ := a
  cases t with
  | base e => exact distinct e b
  | join e => cases (upper_distinct e b).2

theorem below_parent (a : below p h i k) : below p (h+1) (i/2) k := by
  obtain ⟨d,j,t,m,rfl⟩ := a
  refine ⟨d,j,t,by omega,?_⟩
  rw [Nat.div_div_eq_div_mul,←Nat.pow_succ,show h+1-d = (h-d)+1 by omega]

theorem below_unique (a : below p h i k) (b : below q h j k) : p = q ∧ i = j := by
  obtain ⟨_,_,t,_,rfl⟩ := a
  obtain ⟨_,_,u,_,rfl⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := t.unique u
  exact ⟨rfl,rfl⟩

def kids (p : Place) (h i : ℕ) (k : Cell) :=
  below p h (2*i) k ∨ below p h (2*i+1) k

theorem kids_parent (a : kids p h i k) : below p (h+1) i k := by
  rcases a with a|a
  · simpa only [show 2*i/2 = i by omega] using below_parent a
  · simpa only [show (2*i+1)/2 = i by omega] using below_parent a

theorem kids_sep (a : kids p h i k) (b : At q (h+1) j k) : False := by
  rcases a with ⟨_,_,t,m,_⟩|⟨_,_,t,m,_⟩ <;> have := (t.unique b).2.1 <;> omega

#print axioms below_unique
#print axioms kids_sep
end Uniform2754.Calls.Wire
