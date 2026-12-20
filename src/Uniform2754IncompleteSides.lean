import Alias29CoverOpen

namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts
namespace Band
variable {α : Type} {D : Band α} {g G N l r : ℤ} {xs : List α}

/-- Keep the last interval, removing an earlier interval exactly when
its successor can already be reached. -/
theorem Trail.prune (tr : D.Trail g N l r xs) (le : g ≤ G)
    (a b : ℤ) (low : b ≤ r)
    (first : ∀ x ∈ xs, a < D.left x)
    (join : ∀ x tail, xs = x :: tail → D.left x ≤ b+G)
    (finish : xs = [] → b = N) :
    ∃ ys, ys.Sublist xs ∧ D.Trail G N a b ys := by
  induction tr generalizing a b with
  | done =>
    obtain rfl := finish rfl
    exact ⟨[],.slnil,.done⟩
  | @take l r x xs u v t ih =>
    have step := u.2.2
    by_cases skip : ∃ y rest, xs = y :: rest ∧ D.left y ≤ b+G
    · obtain ⟨y,rest,rfl,link⟩ := skip
      obtain ⟨ys,sub,path⟩ := ih a b (by omega)
        (fun z hz => first z (List.mem_cons_of_mem _ hz))
        (by intro z tail eq; cases eq; exact link) (by simp)
      exact ⟨ys,sub.cons x,path⟩
    have next : ∀ y ∈ xs, b+G < D.left y := by
      cases t with
      | done => simp
      | @take _ _ y rest next _ tail =>
        have far : b+G < D.left y := lt_of_not_ge fun e => skip ⟨y,rest,rfl,e⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact far
        exact far.trans_le (next.2.1.trans (Trail.after D tail z mem).2.1.le)
    obtain ⟨ys,sub,path⟩ := ih (b+G) (D.right x) le_rfl next
      (by
        intro y rest eq
        subst xs
        cases t with
        | take q _ _ => exact q.2.1.trans (by omega))
      (by intro eq; subst xs; generalize e : D.right x = c at *; cases t; rfl)
    exact ⟨x::ys,sub.cons_cons x,.take ⟨u.1,join x xs rfl,low.trans_lt step⟩
      (first x (by simp)) path⟩

theorem Trail.loosen (tr : D.Trail g N l r xs) (le : g ≤ G) :
    ∃ ys, ys.Sublist xs ∧ D.Trail G N l r ys := by
  apply tr.prune le l r le_rfl (fun x hx => (Trail.after D tr x hx).2.1)
  · intro x tail eq
    subst xs
    cases tr with
    | take u _ _ => exact u.2.1.trans (by omega)
  · intro eq; subst xs; cases tr; rfl
end Band

theorem Split.symmetric {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ} {y g : ℤ}
    {xs ys : List (Mark H)} (s : Split f p t y g xs ys) :
    ∃ zs, zs.Sublist xs ∧ ((profile f p t 11).side y).Trail g y (-1) 0 zs ∧
      (((profile f p t 11).flip 2048).side (2048-y-g)).Trail g (2048-y-g) (-1) 0 ys := by
  obtain ⟨zs,sub,path⟩ := s.before.loosen (by omega : g-1 ≤ g)
  exact ⟨zs,sub,path,s.after⟩

#print axioms Split.symmetric
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
