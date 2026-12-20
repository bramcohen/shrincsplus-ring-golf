import Uniform2754IncompleteSecondary

namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h j : ℕ} {g d : ℤ}

theorem aligned (f : FrameOf) (p : Tapes H) (t : ℕ) (g : ℤ)
    (m : Mark H) (early : m.i < h) (le : h ≤ j) :
    (fields f p t j g).left m = (fields f p t h g).left m * size (j-h) ∧
    (fields f p t j g).right m = (fields f p t h g).right m * size (j-h) := by
  have e : size (j-m.i-1) = size (h-m.i-1) * size (j-h) := by
    rw [← size_add,show h-m.i-1+(j-h)=j-m.i-1 by omega]
  have u : size j = size h * size (j-h) := by rw [← size_add,Nat.add_sub_of_le le]
  have s : 0 ≤ size (j-h) := by have := size_pos (j-h); omega
  simp only [fields,L,e,max_mul_of_nonneg _ _ s,min_mul_of_nonneg _ _ s,zero_mul,mul_assoc]
  rw [u]; exact ⟨trivial,rfl⟩

private theorem shift {x y d s : ℤ} (hs : 0 < s) :
    x*s ≤ y*s+d ↔ x ≤ y+d/s := by
  have e : x-y ≤ d/s ↔ (x-y)*s ≤ d := Int.le_ediv_iff_mul_le hs
  rw [sub_mul] at e
  omega

/-- Transition with untruncated right ends. Stop when the remaining
distance fits the gap. -/
inductive Steps {α : Type} (D : Band α) (gap N : ℤ) : ℤ → ℤ → List α → Prop
  | done {l r} (stop : N ≤ r+gap) : Steps D gap N l r []
  | take {l r x xs} (live : r+gap < N) (ok : D.allowed x)
      (before : l < D.left x) (join : D.left x ≤ r+gap) (advance : r < D.right x)
      (tail : Steps D gap N (r+gap) (D.right x) xs) : Steps D gap N l r (x::xs)

theorem rescale {xs : List (Mark H)} (le : h ≤ j) (fit : d ≤ g*size j)
    (tr : ((fields f p t j g).clip (g*size j-d)).Trail d (g*size j-d) (-1) 0 xs)
    (early : ∀ m ∈ xs, m.i < h) :
    Steps (fields f p t h g) (d / size (j-h)) (g*size h) (-1) 0 xs := by
  let s := size (j-h)
  have hs : 0 < s := size_pos _
  have eq : g*size j = g*size h*s := by
    rw [mul_assoc,← size_add,Nat.add_sub_of_le le]
  suffices aux : ∀ {l r : ℤ} {ys : List (Mark H)},
      ((fields f p t j g).clip (g*size j-d)).Trail d (g*size j-d) l r ys →
      (∀ m ∈ ys, m.i < h) → ∀ a b : ℤ, (∀ z : ℤ, l < z*s ↔ a < z) →
      r = min (g*size j-d) (b*s) →
      Steps (fields f p t h g) (d/s) (g*size h) a b ys by
    apply aux tr early (-1) 0
    · intro z
      rw [show (-1:ℤ) < z*s ↔ 0 ≤ z*s by omega, mul_nonneg_iff_of_pos_right hs]
      omega
    simp [min_eq_right (sub_nonneg.mpr fit)]
  intro l r ys path
  induction path with
  | done =>
    intro _ a b _ e
    apply Steps.done
    rw [← shift hs,← eq]
    omega
  | @take l r m ms join before tail ih =>
    intro time a b prior e
    have hm := time m (by simp)
    obtain ⟨left,right⟩ := aligned f p t g m hm le
    obtain ⟨ok,link,adv⟩ := join
    simp only [Band.clip,left,right] at before link adv
    have live := (lt_min_iff.mp adv).1
    have same : r = b*s := by omega
    refine Steps.take ?_ ⟨hm,ok.2⟩ ((prior _).mp before) ?_ ?_ ?_
    · rw [← not_le,← shift hs,← eq]; omega
    · rw [← shift hs,← same]; exact link
    · apply (mul_lt_mul_iff_left₀ hs).mp
      rw [← same]; exact (lt_min_iff.mp adv).2
    apply ih (fun x hx => time x (List.mem_cons_of_mem _ hx))
    · intro z; rw [same,← not_le,← not_le (a:=z),shift hs]
    · simp only [Band.clip,right]; rfl

#print axioms rescale
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
