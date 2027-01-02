import Uniform2752RetainedPrefixMatching

/-! For a fixed request list, check only states reached on original
records. The label choices need not be independent. At a leaf it
suffices to recover the record from its tapes and revealed labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {I S L X : Type} [Fintype S] [Fintype L] [DecidableEq L] [DecidableEq X]
    {u n : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L) (tape : I → L → Tape45 u)

omit [Fintype L] [DecidableEq L] in
theorem vacant (l : L) (d : Last) (M p : ℚ) (D : Finset (Tape45 u))
    (pos : 0 ≤ p) (old : tapeBound hw o B l d D M) (b y : ℕ) :
    tapeBound hw o B l (.released b y) ∅ (M*p) := by
  have nn : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
    ((tapeLaw hw o B).total l d M D old)
  refine ⟨by simp,?_⟩
  intro V sub _
  rw [subset_empty.mp sub,sum_empty,zero_mul]
  exact mul_nonneg nn pos

omit [Fintype L] in
theorem sample_source {Y : Type} (f : I → L → Y) (F : Finset I) (l : L) (y : Y)
    (h : y ∈ projection f F l) : ∃ j ∈ F, f j l = y := mem_image.mp h

theorem trace_of_steps (v : Fin n → Records S L X) (pick : Fin n → I → L)
    (date site : Fin n → ℕ) (state : ℕ → I → S) (last : ℕ → I → L → Last)
    (s : S) (b : L → Last) (D : Finset I)
    (start : ∀ i ∈ D, state 0 i = s ∧ last 0 i = b)
    (advance : ∀ t : Fin n, ∀ i ∈ D,
      state (t.val+1) i = (v t).next (state t.val i) (pick t i) ∧
      last (t.val+1) i = Function.update (last t.val i) (pick t i)
        (.released (date t) (site t)))
    (step : ∀ t : Fin n, ∀ i ∈ D, let l := pick t i
      (v t).cost (state t.val i) l ≠ 0 ∧
      ∀ E F : Finset (Tape45 u), F ⊆ E →
        (∀ y ∈ F, ∃ j ∈ D, pick t j = l ∧ tape j l = y) →
        ∀ M, tapeBound hw o B l (last t.val i l) E M →
          tapeBound hw o B l (.released (date t) (site t)) F
            (M * (v t).cost (state t.val i) l))
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, pick t i = pick t j) → i = j) :
    follows (tapeLaw hw o B) tape (((List.ofFn v).map Records.contact).map raw) s b D := by
  induction n generalizing s b D state last with
  | zero =>
    rw [List.ofFn_zero,List.map_nil,List.map_nil,follows]
    exact fun i hi j hj eq => recover i hi j hj eq fun t => Fin.elim0 t
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.map_cons,follows]
    refine ⟨pick 0,?_⟩
    intro l
    let F := D.filter fun i => pick 0 i = l
    have sub : F ⊆ D := filter_subset _ _
    have key : ∀ i ∈ F, pick 0 i = l := fun _ h => (mem_filter.mp h).2
    constructor
    · intro zero
      apply eq_empty_of_forall_notMem
      intro i hi
      have h := (step 0 i (sub hi)).1
      simp only [Fin.val_zero,(start i (sub hi)).1,key i hi] at h
      exact h zero
    intro _
    refine ⟨.released (date 0) (site 0),?_,?_⟩
    · intro M old
      by_cases hf : F.Nonempty
      · obtain ⟨i,hi⟩ := hf
        have h := (step 0 i (sub hi)).2
        simp only [Fin.val_zero,(start i (sub hi)).1,(start i (sub hi)).2,key i hi] at h
        apply h _ _ (project_subset tape sub l) _ M old
        intro y hy
        obtain ⟨j,hj,rfl⟩ := sample_source tape F l y hy
        exact ⟨j,sub hj,key j hj,rfl⟩
      have empty : projection tape F l = ∅ := by simp [projection,not_nonempty_iff_eq_empty.mp hf]
      change (tapeLaw hw o B).cap l (.released (date 0) (site 0)) (projection tape F l) (M * (v 0).cost s l)
      rw [empty]
      exact vacant hw o B l _ _ _ _ ((v 0).hc s l) old _ _
    apply ih (fun t => v t.succ) (fun t => pick t.succ) (fun t => date t.succ)
      (fun t => site t.succ) (fun n => state (n+1)) (fun n => last (n+1))
    · intro i hi
      have h := advance 0 i (sub hi)
      simp only [Fin.val_zero,(start i (sub hi)).1,(start i (sub hi)).2,key i hi] at h
      exact h
    · exact fun t i hi => advance t.succ i (sub hi)
    · intro t i hi
      obtain ⟨nz,h⟩ := step t.succ i (sub hi)
      refine ⟨nz,fun E G le src => h E G le ?_⟩
      intro y hy
      obtain ⟨j,hj,eq,hj'⟩ := src y hy
      exact ⟨j,sub hj,eq,hj'⟩
    intro i hi j hj eq same
    exact recover i (sub hi) j (sub hj) eq
      (Fin.cases ((key i hi).trans (key j hj).symm) same)

#print axioms trace_of_steps
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
