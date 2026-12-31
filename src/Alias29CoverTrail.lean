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
inductive Trail (gap stop : ℤ) : ℤ → ℤ → List α → Prop
 | done {l} : Trail gap stop l stop []
 | take {l r x xs} (u : D.reaches gap r x) (v : l < D.left x)
    (t : Trail gap stop (r+gap) (D.right x) xs) : Trail gap stop l r (x::xs)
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
#print axioms Band.Trail.unique
end Short2755.Primary.RootGame.Alias29.Reentry.Cover
