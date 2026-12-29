import Uniform2752InteriorBandClassCapacity

/-! Width multiplicities for a subset of the actual grid. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Uniform2752InteriorBandTariff Columns.Fanout
open scoped Classical
set_option autoImplicit false

theorem injective_width : Function.Injective width := by
  have h : ∀ i j : Fin 8, width i = width j → i = j := by decide +kernel
  exact fun _ _ => h _ _

theorem choices_width : ∀ i : Fin 8,
    width i ∈ [1,2,4,8,16,32] ∨ width i = 64 ∨ width i = 128 := by
  decide +kernel

theorem fits_width {X : Type} {k : X → Key} {S : Finset X}
    (validAt : ∀ x ∈ S, valid (k x)) (inj : Set.InjOn k S) (b : ℕ) :
    (S.filter fun x => width (kind (k x)) = b).card ≤ W b := by
  let T := S.filter fun x => width (kind (k x)) = b
  have sub : T ⊆ S := filter_subset _ _
  rcases eq_empty_or_nonempty T with empty|⟨x,hx⟩
  · exact (card_eq_zero.mpr empty).le.trans (Nat.zero_le _)
  have eq := (mem_filter.mp hx).2
  have h := full (S := T) (k := k) (fun y hy => validAt y (sub hy))
    (inj.mono sub) (kind (k x)) (fun y hy =>
      injective_width ((mem_filter.mp hy).2.trans eq.symm))
  rw [available,if_pos (Or.inl rfl),eq] at h
  exact h

#print axioms fits_width
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
