import Alias29CoverTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
set_option maxHeartbeats 1700000
variable {α : Type} {D : Band α} {N : ℤ}
theorem spans {l r : ℤ} {xs : List α} (p : D.Trail 0 N l r xs)
    (z : ℤ) (lo : r≤z) (hi : z<N) :
    ∃ x ∈ xs, D.allowed x ∧ D.left x ≤ z ∧ z < D.right x := by
  induction p with
  | done => omega
  | @take l r x xs u v t ih =>
    by_cases h : z < D.right x
    · exact ⟨x,List.mem_cons_self,u.1,le_trans (by simpa using u.2.1) lo,h⟩
    obtain ⟨y,hy,w⟩ := ih (le_of_not_gt h)
    exact ⟨y,List.mem_cons_of_mem _ hy,w⟩
theorem inject {l r : ℤ} {xs : List α} {g : ℤ} (p : D.Trail g N l r xs) :
    Function.Injective (fun j : Fin xs.length => D.right (xs.get j)) := by
  have t := List.nodup_iff_injective_get.mp (Trail.unique D p)
  intro i j h
  have eq : (xs.map D.right).get ⟨i.val,by simp⟩ = (xs.map D.right).get ⟨j.val,by simp⟩ := by
    simpa using h
  have u := congrArg Fin.val (t eq)
  exact Fin.ext u
#print axioms inject
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band

-- rss41003
