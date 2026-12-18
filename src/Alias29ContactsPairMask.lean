import Alias29ContactsPairRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

abbrev Mask := Finset (Fin 4)
abbrev Labeling (m : Mask) (H : Type) := (↥m × Bool) ↪ H

variable {H : Type} {m : Mask}

local instance (f : Labeling m H) (j : H) : Decidable (∃ y, f y = j) := Classical.propDecidable _

def role (f : Labeling m H) (j : H) : Role :=
  if h : ∃ y, f y = j then some (h.choose.1.val,h.choose.2) else none

theorem roleAt (f : Labeling m H) (y : ↥m × Bool) :
    role f (f y) = some (y.1.val,y.2) := by
  have q : ∃ z, f z=f y := ⟨y,rfl⟩
  rw [role,dif_pos q,f.injective q.choose_spec]

def Duties (w : Path) (s : ℕ) (m : Mask) (a : H → Path) :=
  ∀ i ∈ m, 0<s+i.val ∧ ∀ o, ∃ j, (a j).site (s+i.val) =
      pairSite (w.site (s+i.val)) (w.dir (s+i.val-1)) o

theorem distinctRoles {a : H → Path} {w : Path} {s : ℕ}
    {f : ↥m × Bool → H}
    (k : ∀ y, assigned (a (f y)) w s (some (y.1.val,y.2))) :
    Function.Injective f := by
  rintro ⟨i,o⟩ ⟨j,z⟩ u
  have x := (k (i,o)).2
  have y := (k (j,z)).2
  dsimp only at x y
  rw [u] at x
  have d := siteFar x
  have e := siteFar y
  have := separated _ _ d e
  have := separated _ _ e d
  have n : i=j := by
    apply Subtype.ext;apply Fin.ext
    have := i.val.isLt
    have := j.val.isLt
    omega
  subst j
  have h := x.symm.trans y
  have q : o=z := by
    cases o <;> cases z <;> cases k : w.dir (s+i.val.val-1) <;>
      simp [pairSite,Fin.ext_iff,k] at h ⊢ <;> omega
  rw [q]

theorem distribute {w : Path} {s : ℕ} {a : H → Path}
    (k : Duties w s m a) : ∃ f : Labeling m H, ∀ j, assigned (a j) w s (role f j) := by
  have z (y : ↥m × Bool) : ∃ j, assigned (a j) w s (some (y.1.val,y.2)) := by
    obtain ⟨u,v⟩ := k y.1.val y.1.property
    obtain ⟨j,h⟩ := v y.2
    exact ⟨j,u,h⟩
  choose f h using z
  let r : Labeling m H := ⟨f,distinctRoles h⟩
  refine ⟨r,fun j => ?_⟩
  by_cases t : ∃ y, r y = j
  · obtain ⟨y,rfl⟩ := t
    rw [roleAt]
    exact h y
  rw [role,dif_neg t]
  exact trivial

theorem physicalDuties (p : Tapes H) (w : Path) (s : ℕ) (u : H → ℕ → ℕ) (v : ℕ → ℕ)
    (a : ∀ i ∈ m, 0<s+i.val ∧ ¬Direct p w u v (s+i.val-1) ∧
      Immediate p w (s+i.val-1)) :
    Duties w s m (fun j => ⟨p.pos j,p.dir j,p.follows j⟩) := by
  intro i hi
  obtain ⟨l,b,c⟩ := a i hi
  obtain ⟨f,_,e⟩ := pairAssignments b c
  refine ⟨l,fun o => ⟨f o,?_⟩⟩
  have r := e o
  rw [Nat.sub_add_cancel l] at r
  exact r

#print axioms distribute
#print axioms physicalDuties
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
