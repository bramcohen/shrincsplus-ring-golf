import Uniform2754HighSourceOrderedEventOrdEarlyWindow
import Uniform2754HighSourceOrderedEventOrdEarlyRoutes

/-! Choose an explicit arm order, independent of the representation
of a finite set as a list. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ t, path (t+1) = step (path t) (bit t))

def point (t : ℕ) : Position ≃ Site := (Equiv.ofBijective _ (pos_bijective path t)).symm

theorem point_pos (t : ℕ) (z : Position) : pos path t (point path t z) = z :=
  (Equiv.ofBijective _ (pos_bijective path t)).apply_symm_apply z

def first : List Site := (startList bit).map (point path 8)

def pairAt (t : ℕ) : List Arm :=
  let x := rt path bit (t-1)
  [false,true].map fun b => ⟨14-(t+1),t,x,step x b⟩

def ordered : List Arm :=
  ((first path bit).map fun y => ⟨6,7,y,y⟩) ++
    (List.range 5).flatMap fun j => pairAt path bit (8+j)

include hp in
theorem first_perm : (first path bit).Perm (starts8 path bit).toList := by
  apply (List.perm_ext_iff_of_nodup ((start_nodup bit).map (point path 8).injective)
    (nodup_toList _)).mpr
  intro y
  rw [mem_toList,mem_start_pos path bit hp,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [point_pos]
    exact (start_mem bit z).mp hz
  exact fun h => ⟨_,(start_mem bit _).mpr h,(point path 8).apply_symm_apply y⟩

theorem kids_perm (x : Site) :
    [step x false,step x true].Perm (kids {x}).toList := by
  apply (List.perm_ext_iff_of_nodup (by simp [step_ne_bool]) (nodup_toList _)).mpr
  intro y
  simp [two_kids]

theorem pair_perm (j : ℕ) (hj : j ∈ List.range 5) :
    (pairAt path bit (8+j)).Perm (row (fullRoots path bit) (8+j)) := by
  have hj' := List.mem_range.mp hj
  rw [row,fullRoots,if_pos (by omega),toList_singleton,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]
  exact (kids_perm _).map _

theorem flat_perm {X : Type} (l : List X) (f g : X → List Arm)
    (h : ∀ i ∈ l, (f i).Perm (g i)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h i (List.mem_cons_self ..)).append (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

include hp in
theorem ordered_perm :
    (ordered path bit).Perm (arms (fullRoots path bit) (starts8 path bit)) := by
  apply List.Perm.append ((first_perm path bit hp).map _)
  have he : (List.range 5).Perm (range 5).toList :=
    (List.perm_ext_iff_of_nodup List.nodup_range (nodup_toList _)).mpr (by simp)
  refine (flat_perm (List.range 5) _ _ (pair_perm path bit)).trans ?_
  rw [List.flatMap_def,List.flatMap_def]
  exact (he.map _).flatten

#print axioms ordered_perm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
