import Alias29CoverSeparate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Contacts
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ} {y g : ℤ} {xs ys : List (Mark H)}
theorem Split.roles (h : Split f p t y g xs ys) :
    Function.Injective (fun i => role (Sum.elim xs.get ys.get i)) := by
  let D := profile f p t 11
  have l (i : Fin xs.length) : D.allowed (xs.get i) ∧ D.left (xs.get i)<y+(g-1) ∧ D.right (xs.get i)≤y :=
    Band.sided h.before _ (List.get_mem _ _)
  have r (j : Fin ys.length) : D.allowed (ys.get j) ∧ 2048-D.right (ys.get j)<2048-y-g+g ∧
      2048-D.left (ys.get j)≤2048-y-g :=
    Band.sided h.after _ (List.get_mem _ _)
  apply roleUnique (f:=f) (p:=p) (t:=t)
  · rintro (i|j)
    · exact (l i).1
    · exact (r j).1
  · refine Band.separate D.left xs.get ys.get (Band.injectLeft (D:=D.side y) h.before) ?_ ?_
    · intro i j e
      apply Band.inject h.after
      exact congrArg (fun n : ℤ => 2048-n) e
    · intro i j
      have a := (l i).2.1
      have b := (r j).2.2
      omega
  · refine Band.separate D.right xs.get ys.get (Band.inject (D:=D.side y) h.before) ?_ ?_
    · intro i j e
      apply Band.injectLeft h.after
      exact congrArg (fun n : ℤ => 2048-n) e
    · intro i j
      have a := (l i).2.2
      have b := (r j).2.1
      omega
theorem Split.length [Fintype H] (h : Split f p t y g xs ys) :
    xs.length + ys.length ≤ Fintype.card H + 2 := by
  simpa using Fintype.card_le_of_injective _ h.roles
#print axioms Split.length
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
