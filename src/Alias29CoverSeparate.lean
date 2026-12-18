import Alias29CoverAlias
import Alias29CoverOpen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
set_option maxHeartbeats 1700000
variable {α : Type} {D : Band α} {N l r g : ℤ} {xs : List α}
theorem Trail.uniqueLeft (p : D.Trail g N l r xs) : (xs.map D.left).Nodup := by
  induction p with
  | done => simp
  | @take l r x xs u v t ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
    exact (ne_of_gt (lt_of_le_of_lt u.2.1 (Trail.after D t y hy).2.1)) e
theorem injectLeft (p : D.Trail g N l r xs) :
    Function.Injective (fun j : Fin xs.length => D.left (xs.get j)) := by
  have t := List.nodup_iff_injective_get.mp p.uniqueLeft
  intro i j h
  have eq : (xs.map D.left).get ⟨i.val,by simp⟩ = (xs.map D.left).get ⟨j.val,by simp⟩ := by
    simpa using h
  have u := congrArg Fin.val (t eq)
  exact Fin.ext u
theorem sided (p : (D.side N).Trail g N l r xs) (x : α) (hx : x ∈ xs) :
    D.allowed x ∧ D.left x < N+g ∧ D.right x ≤ N := by
  induction p with
  | done => simp at hx
  | @take l r y ys u v t ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · have hr : r<D.right x := u.2.2
      have hn : D.right x ≤ N := u.1.2
      have hl : D.left x ≤ r+g := u.2.1
      exact ⟨u.1.1,by omega,hn⟩
    exact ih h
theorem separate {β γ : Type} (f : α → ℤ) (a : β → α) (b : γ → α)
    (ha : Function.Injective (fun i => f (a i))) (hb : Function.Injective (fun i => f (b i)))
    (lt : ∀ i j, f (a i)<f (b j)) :
    Function.Injective (fun i => f (Sum.elim a b i)) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (ha h)
  · exact (ne_of_lt (lt i j) h).elim
  · exact (ne_of_gt (lt j i) h).elim
  · exact congrArg Sum.inr (hb h)
#print axioms injectLeft
#print axioms sided
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
