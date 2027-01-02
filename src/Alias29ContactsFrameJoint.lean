import Alias29ContactsTable
import Alias29SyntheticPack
import Alias29ContactsFill
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
section
open Contacts Paths Finset
open scoped Classical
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

open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ} {g : H → Stage}

abbrev Arr (g : H → Stage) (u b : ℕ) := Σ f : Frame g, f.Pick (starts u b)
def schedule (i : Arr g u b) := i.1.emit (starts u b) i.2

theorem scheduled [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (mark : (H → Run) → H → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ r z, 0 ≤ V r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      (∀ j, History p key w (T j) (b+1) (N j) ((g j).after b (r j) (mark r j))) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Arr g u b, ∑ z, let r := schedule i
      (∏ j, cost (g j) u b (mark r j) (r j)) * V r z := by
  let family (i : Arr g u b) (j : H) := sector p w b (S j) (schedule i j)
  have cover : ∀ x ∈ Fintype.piFinset S, ∃ i, x ∈ Fintype.piFinset (family i) := by
    intro x hx
    have e := Fintype.mem_piFinset.mp hx
    choose i hi using fun j => menuCover hu hw (hp j) hb (old j) (x j) (e j)
    obtain ⟨a,v,m⟩ := Frame.cover (u:=u) (b:=b) (g:=g) (picked i)
      (fun j => List.get_mem _ _)
    refine ⟨⟨a,v⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    change x j ∈ sector p w b (S j) (a.emit (starts u b) v j)
    rw [m]
    exact hi j
  rw [mul_sum]
  refine (splitSum _ _ cover _ (fun x => sum_nonneg (fun z _ => hf x z))).trans ?_
  apply sum_le_sum
  intro i _
  let r := schedule i
  let T := family i
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j, (T j).Nonempty
  · have m : ∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j) :=
      fun _ _ hx => (mem_filter.mp hx).2
    have sub : ∀ j, T j ⊆ S j := fun _ => filter_subset ..
    have a := fun j => (advance hu hw (hp j) hb (old j) (sub j) (ne j) (m j) (mark r j)).2
    exact next r T _ sub ne m a z
  have e : Fintype.piFinset (family i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact ne (fun j => ⟨x j,Fintype.mem_piFinset.mp hx j⟩)
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg
    ((Nat.cast_nonneg _).trans (totalHistory hu hw (old j))) (costPos ..)) (hv _ _)

theorem replay [DecidableEq X]
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : (H → Run) → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Count → (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ s r z, 0 ≤ V s r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V o'.count r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Arr g u b, ∑ z, let r := schedule i
      coefficient u o (detail r) r * V (dest o.count (detail r) r) r z := by
  refine (scheduled hu hw hp hb old (fun r => useTag (detail r) r) f hf
    (fun r => V (dest o.count (detail r) r) r) (fun r => hv _ r) ?_).trans ?_
  · intro r T N sub ne m hist z
    have phys : ∀ j, ∃ x ∈ S j, Models (p x) w (4*b) (r j) := by
      intro j
      obtain ⟨x,hx⟩ := ne j
      exact ⟨x,sub j hx,m j x hx⟩
    have v : ∀ j, (r j).valid := by
      intro j
      obtain ⟨_,_,h⟩ := phys j
      exact h.1
    obtain ⟨a,e⟩ := nextCount o _ (legalPhysical old phys (detail r)) v
    have h := next r T N sub ne m _ a hist z
    rw [e] at h
    exact h
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j)))
  exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (coefficientBound hu o _ _) (hv ..)
#print axioms replay
end
end Short2755.Primary.RootGame.Alias29.Reentry
