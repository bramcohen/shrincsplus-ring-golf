import Alias29ContactsTable
import Alias29SyntheticPack
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] {g : H → Stage} {s : ℕ}

abbrev Frame (g : H → Stage) := {f : H → Option Bool // ∀ j, (g j).live=true → f j=some false}
namespace Frame

def active (f : Frame g) := univ.filter fun j => f.val j ≠ none
abbrev Act (f : Frame g) := ↥f.active
def late (f : Frame g) (j : H) := f.val j == some true
def runs (f : Frame g) (s : ℕ) (j : f.Act) :=
  if (g j.val).live then rootRuns else activeRuns s (f.late j.val)

abbrev Pick (f : Frame g) (s : ℕ) := (j : f.Act) → Fin (f.runs s j).length
def emit (f : Frame g) (s : ℕ) (i : f.Pick s) (j : H) :=
  if h : j ∈ f.active then (f.runs s ⟨j,h⟩).get (i ⟨j,h⟩) else Run.dark

theorem activeAt (f : Frame g) (s : ℕ) (i : f.Pick s) (j : f.Act) :
    f.emit s i j.val = (f.runs s j).get (i j) := by
  rw [emit,dif_pos j.property]

omit [Fintype H] in
theorem activeTraits {r : Run} {late : Bool} (h : r ∈ activeRuns s late) :
    r ≠ .dark ∧ decide (2 ≤ r.first)=late := by
  obtain ⟨i,g,m⟩ := List.mem_flatMap.mp h
  have t := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp g).2).2
  simp only [inRuns,List.mem_cons,List.mem_map] at m
  rcases m with rfl|rfl|⟨j,_,rfl⟩ <;> exact ⟨by simp,t⟩

theorem traits (f : Frame g) (s : ℕ) (i : f.Pick s) (j : f.Act) :
    f.emit s i j.val ≠ .dark ∧
      ((g j.val).live=false → decide (2 ≤ (f.emit s i j.val).first) = f.late j.val) := by
  have h := List.get_mem (f.runs s j) (i j)
  rw [←activeAt] at h
  rw [runs] at h
  split at h
  · simp only [rootRuns,List.mem_map] at h
    obtain ⟨_,_,e⟩ := h
    rw [←e]
    exact ⟨by simp,by intro a;simp_all⟩
  · exact ⟨(activeTraits h).1,fun _ => (activeTraits h).2⟩

theorem movingEq (f : Frame g) (s : ℕ) (i : f.Pick s) :
    moving (f.emit s i) = f.active := by
  ext j
  simp only [moving,mem_filter,mem_univ,true_and]
  by_cases h : j ∈ f.active
  · exact iff_of_true (f.traits s i ⟨j,h⟩).1 h
  simp [emit,h]

theorem cover {u b : ℕ} (r : H → Run) (hr : ∀ j, r j ∈ menu (g j) u b) :
    ∃ f : Frame g, ∃ i : f.Pick (starts u b), f.emit (starts u b) i = r := by
  let k (j : H) := if (g j).live then some false else
    if r j=.dark then none else some (decide (2 ≤ (r j).first))
  let f : Frame g := ⟨k,by intro j hj;simp [k,hj]⟩
  have m (j : f.Act) : r j.val ∈ f.runs (starts u b) j := by
    have y := hr j.val
    rw [runs]
    by_cases z : (g j.val).live=true
    · simpa [menu,z] using y
    rw [if_neg z]
    have d : r j.val ≠ .dark := by
      have a := (mem_filter.mp j.property).2
      intro e
      exact a (by simp [f,k,z,e])
    have q : f.late j.val = decide (2 ≤ (r j.val).first) := by
      simp [late,f,k,z,d]
    simp only [menu,if_neg z,List.mem_cons,List.mem_append,d,false_or] at y
    rcases y with a|a <;> rw [q,(activeTraits a).2] <;> exact a
  choose i hi using fun j => List.mem_iff_get.mp (m j)
  refine ⟨f,i,?_⟩
  funext j
  rw [emit]
  split
  · rename_i h; exact hi ⟨j,h⟩
  · rename_i h
    by_contra d
    apply h
    cases e : (g j).live <;> simp [active,f,k,e,Ne.symm d]

def atoms (f : Frame g) (s v : ℕ) (j : f.Act) :=
  (f.runs s j).map (Run.atom v)
theorem atomsEq (f : Frame g) (s v : ℕ) (j : f.Act) :
    f.atoms s v j = if (g j.val).live then aligned 0 else cohort s v (f.late j.val) := by
  unfold atoms runs
  split <;> first | exact rootMap _ | exact activeMap .. 

abbrev Main (f : Frame g) := {j : f.Act // (g j.val).live=true}
abbrev Side (f : Frame g) := {j : f.Act // ¬(g j.val).live=true}
abbrev Early (f : Frame g) := {j : f.Side // ¬f.late j.val.val=true}
abbrev Late (f : Frame g) := {j : f.Side // f.late j.val.val=true}

def split (f : Frame g) :
    f.Act ≃ Groups (Fintype.card f.Main) (Fintype.card f.Early) (Fintype.card f.Late) :=
  (Equiv.sumCompl (fun j : f.Act => (g j.val).live=true)).symm.trans
    (Equiv.sumCongr (Fintype.equivFin f.Main)
      ((Equiv.sumCompl (fun j : f.Side => f.late j.val.val=true)).symm.trans
        ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Fintype.equivFin f.Early)
          (Fintype.equivFin f.Late)))))

theorem profile (f : Frame g) (s v : ℕ) :
    f.atoms s v = fun j => profiles s v _ _ _ (f.split j) := by
  funext j
  rw [atomsEq]
  obtain ⟨a,h⟩ := (Equiv.sumCompl (fun j : f.Act => (g j.val).live=true)).surjective j
  subst j
  rcases a with j|j
  · simp [split,profiles,j.property]
  obtain ⟨a,h⟩ := (Equiv.sumCompl (fun j : f.Side => f.late j.val.val=true)).surjective j
  subst j
  rcases a with j|j
  · simp [split,profiles,j.property,j.val.property]
  · simp [split,profiles,j.property,j.val.property]

end Frame
#print axioms Frame.cover
#print axioms Frame.profile
end
end Short2755.Primary.RootGame.Alias29.Reentry
