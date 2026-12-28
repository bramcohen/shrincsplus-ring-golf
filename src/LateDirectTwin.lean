import LateDirectMarker

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
noncomputable section
set_option maxHeartbeats 1800000

def Twin (C R B z x y : ℕ) : Prop :=
  ∃ p q, z = p + R*q ∧ p ≤ B ∧ Under C x p ∧ Under C y q

namespace Twin

variable {C R B z x y A v s t : ℕ}

theorem start (h : C ≤ B) (R x y : ℕ) : Twin C R B (min B x + R*y) x y := by
  refine ⟨_,_,rfl,min_le_left _ _,?_,Or.inl le_rfl⟩
  rcases le_total B x with l|l
  · exact Or.inr (le_min h (h.trans l))
  exact Or.inl (le_min l le_rfl)

theorem zero (C R B : ℕ) : Twin C R B 0 0 0 :=
  ⟨0,0,by simp,Nat.zero_le _,Or.inl le_rfl,Or.inl le_rfl⟩

theorem widen (h : Twin C R B z x y) (le : B ≤ A) : Twin C R A z x y := by
  obtain ⟨p,q,e,u,r⟩ := h
  exact ⟨p,q,e,u.trans le,r⟩

theorem add (h : Twin C R B z x y) (g : Twin C R A v s t) :
    Twin C R (B+A) (z+v) (x+s) (y+t) := by
  obtain ⟨p,q,rfl,u,l,r⟩ := h
  obtain ⟨a,b,rfl,w,d,f⟩ := g
  exact ⟨p+a,q+b,by ring,Nat.add_le_add u w,l.add d,r.add f⟩

theorem mul (h : Twin C R B z x y) (k : ℕ) : Twin C R (k*B) (k*z) (k*x) (k*y) := by
  obtain ⟨p,q,rfl,u,l,r⟩ := h
  exact ⟨k*p,k*q,by ring,Nat.mul_le_mul_left _ u,l.scale k,r.scale k⟩

theorem sum {f g h : ℕ → ℕ} {n : ℕ} (a : ∀ j < n, Twin C R B (f j) (g j) (h j)) :
    Twin C R (n*B) (total f n) (total g n) (total h n) := by
  induction n with
  | zero => exact zero _ _ _
  | succ n ih =>
    rw [total,total,total,Nat.succ_mul]
    exact (ih (fun j hj => a j (by omega))).add (a n (by omega))

theorem split (h : Twin C R B z x y) (small : B < R) :
    Under C x (z%R) ∧ Under C y (z/R) := by
  obtain ⟨p,q,rfl,u,l,r⟩ := h
  have hp := lt_of_le_of_lt u small
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
    Nat.add_mul_div_left _ _ (by omega : 0 < R),Nat.div_eq_of_lt hp,zero_add]
  exact ⟨l,r⟩

end Twin
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
