import Uniform2754ChainRepairGapReverseTrail
import Mathlib.Tactic.Choose

/-! Sum an arbitrary finite collection of trails through a linear recurrence.
The row at b indexes the upper bound x on the previous endpoint plus gap. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
open Finset
open scoped Classical
variable {α β : Type} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]

noncomputable def incoming (D : Band α) (g x b : ℤ) (t : α) :=
  (Ico 0 b).filter fun r => D.left t ≤ r+g ∧ r+g < x

structure RowBound (D : Band α) (g stop : ℤ) (weight : List α → β) (value : ℤ → ℤ → β) where
  tile : ℤ → α
  unique : ∀ b, 0 < b → b ≤ stop → ∀ t, D.allowed t → D.right t = b → t = tile b
  step : α → β →+ β
  mono : ∀ t, Monotone (step t)
  add : ∀ xs t, weight (xs ++ [t]) = step t (weight xs)
  zero : ∀ x, 0 ≤ value 0 x
  start : ∀ x, -1 < x → weight [] ≤ value 0 x
  row : ∀ b, 0 < b → b ≤ stop → ∀ x,
    (∑ r ∈ incoming D g x b (tile b), step (tile b) (value r (D.left (tile b)))) ≤ value b x

namespace RowBound
variable {D : Band α} {g stop : ℤ} {weight : List α → β} {value : ℤ → ℤ → β}

theorem bound (c : RowBound D g stop weight value) (b x : ℤ) (hb : 0 ≤ b) (ht : b ≤ stop)
    (S : Finset (List α)) (ok : ∀ xs ∈ S, D.Before g x b xs) :
    (∑ xs ∈ S, weight xs) ≤ value b x := by
  by_cases e : b = 0
  · subst b
    rcases S.eq_empty_or_nonempty with rfl|⟨xs,hx⟩
    · simpa using c.zero x
    have hn := (ok xs hx).zero
    have hs : S = {[]} := by
      ext ys
      rw [mem_singleton]
      exact ⟨fun h => (ok ys h).zero.2,fun h => (hn.2.trans h.symm) ▸ hx⟩
    rw [hs,sum_singleton]
    exact c.start x hn.1
  have pos : 0 < b := by omega
  let t := c.tile b
  have split (xs : List α) (hx : xs ∈ S) :
      ∃ r, r ∈ incoming D g x b t ∧ D.Before g (D.left t) r xs.dropLast ∧
        xs = xs.dropLast ++ [t] := by
    obtain ⟨a,r,ys,u,v,hr,lt,l,h,p,rfl⟩ := (ok xs hx).last pos
    have eq : a = t := c.unique b pos ht a u v
    subst a
    refine ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨hr,lt⟩,l,h⟩,?_⟩
    simpa using p
  choose! index hi using split
  have maps : ∀ xs ∈ S, index xs ∈ incoming D g x b t := fun xs hx => (hi xs hx).1
  rw [← sum_fiberwise_of_maps_to maps]
  refine le_trans (sum_le_sum ?_) (c.row b pos ht x)
  intro r hr
  have h := mem_Ico.mp (mem_filter.mp hr).1
  let U := S.filter fun xs => index xs = r
  have last (xs) (hx : xs ∈ U) : xs = xs.dropLast ++ [t] :=
    (hi xs (mem_filter.mp hx).1).2.2
  have inj : Set.InjOn List.dropLast (U : Set (List α)) := by
    intro a ha z hz eq
    exact (last a ha).trans ((congrArg (fun l => l ++ [t]) eq).trans (last z hz).symm)
  have smaller : ∀ ys ∈ U.image List.dropLast, D.Before g (D.left t) r ys := by
    intro ys hy
    obtain ⟨xs,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,eq⟩ := mem_filter.mp hx
    rw [← eq]
    exact (hi xs hs).2.1
  refine le_trans ?_ (c.mono t (bound c r (D.left t) h.1 (h.2.le.trans ht) _ smaller))
  rw [map_sum,sum_image inj]
  refine le_of_eq (sum_congr rfl fun xs hx => ?_)
  exact (congrArg weight (last xs hx)).trans (c.add _ _)
termination_by b.toNat
decreasing_by omega

#print axioms bound
end RowBound
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
