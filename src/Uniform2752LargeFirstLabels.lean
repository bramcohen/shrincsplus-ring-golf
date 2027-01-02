import Uniform2752LargeFirstChoices
import Alias29ContactsMarkDistinct

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Pick (xs : List Arc) (ys : List Marker) := Fin xs.length ⊕ Fin ys.length

def pickAge (xs : List Arc) (ys : List Marker) : Pick xs ys → ℕ
  | .inl i => (xs.get i).1.val
  | .inr i => 6 + (ys.get i).1.val

def coordX (xs : List Arc) (ys : List Marker) : Pick xs ys → ℤ
  | .inl i => (xs.get i).2.val
  | .inr i => (ys.get i).2.val

theorem pick_inj {xs : List Arc} {ys : List Marker} (hx : xs.Nodup) (hy : ys.Nodup) :
    Function.Injective (fun i => (pickAge xs ys i, coordX xs ys i)) := by
  intro i j he
  have a := congrArg Prod.fst he
  have b := congrArg Prod.snd he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [pickAge,coordX] at a b
      exact congrArg Sum.inl (hx.get_inj_iff.mp (Prod.ext (Fin.ext a) (Fin.ext (by omega))))
    | inr j => simp only [pickAge] at a; omega
  | inr i =>
    cases j with
    | inl j => simp only [pickAge] at a; omega
    | inr j =>
      simp only [pickAge,coordX] at a b
      exact congrArg Sum.inr (hy.get_inj_iff.mp (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem pick_size {q : ℕ} {xs : List Arc} {ys : List Marker}
    (e : Pick xs ys ↪ Fin q) : xs.length + ys.length ≤ q := by
  simpa [Pick] using Fintype.card_le_of_injective e e.injective

theorem pick_labels {q t : ℕ} {p : Tapes (Fin q)} {f : FrameOf}
    {xs : List Arc} {ys : List Marker} (hx : Enumerated xs)
    (sub : xs.toFinset ⊆ pool f p t) (hy : ys.Nodup)
    (hit : ∀ x ∈ ys, x ∈ occupied f p t) :
    ∃ e : Pick xs ys ↪ Fin q, ∀ i, f.marker p t (pickAge xs ys i) (coordX xs ys i) (e i) := by
  have nd : xs.Nodup := hx.increasing.imp (fun {x y} h eq => by subst y; exact lt_irrefl _ h.1)
  have mark : ∀ i, ∃ l, f.marker p t (pickAge xs ys i) (coordX xs ys i) l := by
    rintro (i|i)
    · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (sub (List.mem_toFinset.mpr (xs.get_mem i)))).2
    · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hit _ (ys.get_mem i))).2
  choose lbl h using mark
  have lim : ∀ i, pickAge xs ys i ≤ 9 := by rintro (i|i) <;> simp only [pickAge] <;> omega
  exact ⟨⟨lbl,FrameOf.injectiveMarks _ _ _ h lim (pick_inj nd hy)⟩,h⟩

#print axioms pick_labels
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
