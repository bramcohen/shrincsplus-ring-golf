import Uniform2752MarkedVisits
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

private def low (y : Site) : Site := ⟨y.val/2, by omega⟩
private def high (y : Site) : Site := ⟨(y.val+2049)/2, by omega⟩

private theorem parent_cases {x y : Site} (h : Pair x y) :
    x = low y ∨ x = high y := by
  obtain ⟨c,e⟩ : ∃ c, step x c = y := by
    rcases h with h | h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  have z := congrArg Fin.val e
  have hb : c.toNat < 2 := by cases c <;> decide
  simp only [step] at z
  simp only [Fin.ext_iff,low,high]
  by_cases u : 2*x.val+c.toNat < 2049
  · rw [Nat.mod_eq_of_lt u] at z
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at z
    omega

private theorem sum_rate {T : Type} [DecidableEq T] {A B S : Finset T} {d m : ℕ}
    (sub : S ⊆ A ∪ B) (l : A.card * (2*d) ≤ m) (r : B.card * (2*d) ≤ m) :
    S.card * d ≤ m := by
  have e := Nat.mul_le_mul_right d ((card_le_card sub).trans (card_union_le A B))
  rw [Nat.add_mul] at e
  rw [Nat.mul_left_comm] at l r
  omega

theorem four_rate (k : Fin 3) (w : Path) (S U : Finset Ticket) {d : ℕ}
    (sub : ∀ x ∈ S, x ∈ U ∧ resolves (Event.path k x) w 24)
    (cap : ∀ t, 24 ≤ t → t ≤ 25 → ∀ y,
      (U ∩ visit k t y).card * (2*(2*d)) ≤ Fintype.card Ticket) :
    S.card * d ≤ Fintype.card Ticket := by
  let two := fun t y => (U ∩ visit k t (low y)) ∪ (U ∩ visit k t (high y))
  have bound (t : ℕ) (lo : 24 ≤ t) (hi : t ≤ 25) (y : Site) :
      (two t y).card * (2*d) ≤ Fintype.card Ticket :=
    sum_rate (Finset.Subset.refl _) (cap t lo hi (low y)) (cap t lo hi (high y))
  have mem (x : Ticket) (hx : x ∈ U) (t : ℕ) (y : Site)
      (h : Pair ((Event.path k x).site t) y) : x ∈ two t y := by
    simp only [two,mem_union,mem_inter,hx,true_and,visit,mem_filter,mem_univ]
    exact parent_cases h
  let y := Sibling w 24
  refine sum_rate ?_ (bound 24 le_rfl (by decide) y)
    (bound 25 (by decide) le_rfl (step y false))
  intro x hx
  obtain ⟨u,r⟩ := sub x hx
  exact mem_union.mpr (Or.imp (mem x u 24 y) (mem x u 25 (step y false)) r)

#print axioms four_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
