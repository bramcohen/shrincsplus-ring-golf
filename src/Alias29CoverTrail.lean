import Alias29ContactsDeepSplit
import Alias29ContactsEdges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open Finset Contacts Geometry
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {α : Type}
structure Band (α : Type) where
  left : α → ℤ
  right : α → ℤ
  allowed : α → Prop
namespace Band
variable (D : Band α)
def reaches (gap r : ℤ) (x : α) : Prop :=
  D.allowed x ∧ D.left x ≤ r+gap ∧ r < D.right x
def bridges (gap start stop : ℤ) : Prop :=
  ∀ r, start ≤ r → r < stop → ∃ x, D.reaches gap r x
inductive Trail (gap stop : ℤ) : ℤ → ℤ → List α → Prop
  | done {l} : Trail gap stop l stop []
  | take {l r x xs} (u : D.reaches gap r x) (v : l < D.left x)
      (t : Trail gap stop (r+gap) (D.right x) xs) : Trail gap stop l r (x::xs)
theorem greedy {gap start stop : ℤ} (h : D.bridges gap start stop)
    (m : ∀ x, D.allowed x → D.right x ≤ stop) {l r : ℤ}
    (lo : start ≤ r) (hi : r ≤ stop)
    (past : ∀ x, D.allowed x → D.left x ≤ l → D.right x ≤ r) :
    ∃ xs, D.Trail gap stop l r xs := by
  by_cases e : r=stop
  · subst r;exact ⟨[],.done⟩
  obtain ⟨a,ha⟩ := h r lo (by omega)
  let ends := (Icc r stop).filter fun y => ∃ x, D.reaches gap r x ∧ D.right x = y
  have ne : ends.Nonempty := ⟨D.right a,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨ha.2.2.le,m a ha.1⟩,a,ha,rfl⟩⟩
  obtain ⟨x,hx,he⟩ := (mem_filter.mp (ends.max'_mem ne)).2
  have step : r < D.right x := hx.2.2
  have prev : l < D.left x := lt_of_not_ge fun u => (not_lt.mpr (past x hx.1 u)) step
  have next (y : α) (hy : D.allowed y) (ey : D.left y ≤ r+gap) : D.right y ≤ D.right x := by
    by_cases f : r < D.right y
    · rw [he]
      exact le_max' ends _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨f.le,m y hy⟩,y,⟨hy,ey,f⟩,rfl⟩)
    omega
  obtain ⟨xs,u⟩ := greedy h m (lo.trans step.le) (m x hx.1) next
  exact ⟨x::xs,.take hx prev u⟩
termination_by (stop-r).toNat
decreasing_by omega
theorem Trail.after {gap stop l r : ℤ} {xs : List α} (p : D.Trail gap stop l r xs)
    (x : α) (hx : x ∈ xs) : D.allowed x ∧ l < D.left x ∧ r < D.right x := by
  induction p with
  | done => simp at hx
  | @take l r y ys u v t ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨u.1,v,u.2.2⟩
    obtain ⟨a,b,c⟩ := ih h
    exact ⟨a,lt_trans (v.trans_le u.2.1) b,lt_trans u.2.2 c⟩
theorem Trail.unique {gap stop l r : ℤ} {xs : List α} (p : D.Trail gap stop l r xs) :
    (xs.map D.right).Nodup := by
  induction p with
  | done => simp
  | @take l r x xs u v t ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    rintro hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
    exact (ne_of_gt (Trail.after D t y hy).2.2) e
end Band
#print axioms Band.greedy
#print axioms Band.Trail.unique
end Short2755.Primary.RootGame.Alias29.Reentry.Cover

-- rss41003
