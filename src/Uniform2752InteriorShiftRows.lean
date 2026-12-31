import Uniform2752InteriorOrderedPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
set_option autoImplicit false
set_option maxHeartbeats 1600000

def child8 (f : Fin 8) (b : Bool) : Fin 8 :=
  ⟨(2*f.val+b.toNat)%8, by omega⟩

def below8 (f g : Fin 8) : Prop := f.val &&& g.val = f.val

def flip8 (f g h : Fin 8) : Fin 8 :=
  ⟨(h.val ^^^ ((child8 f false).val ^^^ (child8 g false).val)) % 8, by omega⟩

theorem flip8_spec : ∀ f g h : Fin 8,
    flip8 f g (flip8 f g h) = h ∧
    ∀ b : Bool, flip8 f g (child8 f b) = child8 g b := by decide +kernel

theorem child8_order : ∀ f g : Fin 8, below8 f g →
    ∀ b : Bool, below8 (child8 f b) (child8 g b) := by
  unfold below8
  decide +kernel

theorem child8_pair : ∀ f : Fin 8, below8 (child8 f false) (child8 f true) := by
  unfold below8
  decide +kernel

theorem two_children {m n : ℕ} {K : Type} (pack : Fin n ≃ Fin 8 × K)
    (flag : Fin m → Fin 8) (P : Fin m → Fin m → Prop)
    (R : Fin n → Fin n → Prop) (M : Fin m → Fin n → ℕ)
    (support : ∀ i t, M i t ≠ 0 → ∃ b, (pack t).1 = child8 (flag i) b)
    (check : ∀ i j, P i j → ∀ b z,
      let x := pack.symm (child8 (flag i) b,z)
      let y := pack.symm (child8 (flag j) b,z)
      M i x ≤ M j y ∧ R x y) :
    ShiftRows P R M := by
  intro i j hij
  let swap := fun t : Fin n =>
    pack.symm (flip8 (flag i) (flag j) (pack t).1, (pack t).2)
  have inv (t : Fin n) : swap (swap t) = t := by
    unfold swap
    rw [pack.apply_symm_apply]
    change pack.symm (flip8 (flag i) (flag j) (flip8 (flag i) (flag j) (pack t).1), (pack t).2) = t
    rw [(flip8_spec (flag i) (flag j) (pack t).1).1]
    exact pack.symm_apply_apply t
  refine ⟨⟨swap,swap,inv,inv⟩,?_⟩
  intro t
  change M i t ≤ M j (swap t) ∧ (M i t ≠ 0 → R t (swap t))
  by_cases hz : M i t = 0
  · exact ⟨hz.le.trans (Nat.zero_le _),fun ne => (ne hz).elim⟩
  obtain ⟨b,bit⟩ := support i t hz
  have src : pack.symm (child8 (flag i) b,(pack t).2) = t := by
    rw [← bit]
    exact pack.symm_apply_apply t
  have dst : swap t = pack.symm (child8 (flag j) b,(pack t).2) := by
    unfold swap
    rw [bit, (flip8_spec (flag i) (flag j) (pack t).1).2 b]
  have h := check i j hij b (pack t).2
  dsimp only at h
  rw [src, ← dst] at h
  exact ⟨h.1,fun _ => h.2⟩

#print axioms flip8_spec
#print axioms child8_order
#print axioms child8_pair
#print axioms two_children
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
