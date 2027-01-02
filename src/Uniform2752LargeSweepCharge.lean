import Uniform2752LargeSweepResidual

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section


section
variable {X : Type} [DecidableEq X]

/-- Total assignments are padded with none off the destination set.
The edge relation records the chronological restrictions. -/
def admissible (E : X → X → Prop) (A R : Finset X) (f : X → Option X) : Prop :=
  distinct f ∧ ∀ y x, f y = some x → x ∈ A ∧ y ∈ R ∧ E x y

def keep (U : Finset X) (z : Option X) : Option X :=
  z.bind (fun x => if x ∈ U then some x else none)

theorem keep_iff (U : Finset X) (z : Option X) (x : X) :
    keep U z = some x ↔ z = some x ∧ x ∈ U := by
  cases z with
  | none => simp [keep]
  | some y =>
    by_cases hy : y ∈ U <;> by_cases eq : y = x <;> simp_all [keep]

/-- Edges supplied by the newest root, whose monomial is U. -/
def newest (U R : Finset X) (f : X → Option X) (y : R) := keep U (f y.val)

def earlier (U : Finset X) (f : X → Option X) (y : X) :=
  if keep U (f y) = none then f y else none

theorem earlier_iff (U : Finset X) (f : X → Option X) (y x : X) :
    earlier U f y = some x ↔ f y = some x ∧ x ∉ U := by
  unfold earlier
  cases f y with
  | none => simp [keep]
  | some z =>
    by_cases h : z ∈ U <;> by_cases eq : z = x <;> simp_all [keep]

theorem newest_distinct (U R : Finset X) {f : X → Option X} (d : distinct f) :
    distinct (newest U R f) := by
  intro y z x hy hz
  exact Subtype.ext (d _ _ x ((keep_iff _ _ _).mp hy).1 ((keep_iff _ _ _).mp hz).1)

theorem split_valid {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) :
    admissible E A (W ∪ residual R (newest U R f)) (earlier U f) := by
  constructor
  · exact fun y z x hy hz => ok.1 y z x ((earlier_iff _ _ _ _).mp hy).1
      ((earlier_iff _ _ _ _).mp hz).1
  · intro y x hx
    obtain ⟨eq,ne⟩ := (earlier_iff _ _ _ _).mp hx
    obtain ⟨mem,place,edge⟩ := ok.2 y x eq
    refine ⟨(mem_union.mp mem).resolve_right ne,?_,edge⟩
    rcases mem_union.mp place with hy | hy
    · exact mem_union_left _ hy
    · refine mem_union_right _ (mem_filter.mpr ⟨hy,fun h => ?_⟩)
      simp [newest,eq,keep,ne]
end

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Edges from U cannot go to U or the older sites in W. This includes the guard case
when all guard witnesses are in the downstream set R. -/
def outward (E : X → X → Prop) (U W : Finset X) :=
  ∀ x ∈ U, ∀ y ∈ W, ¬ E x y

theorem no_local {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W)
    (y : X) (hy : y ∉ R ∨ y ∈ W) : keep U (f y) = none := by
  cases eq : keep U (f y) with
  | none => rfl
  | some x =>
    obtain ⟨src,hx⟩ := (keep_iff _ _ _).mp eq
    obtain ⟨_,mem,e⟩ := ok.2 y x src
    have hu : y ∈ W := hy.elim (fun h => (mem_union.mp mem).resolve_right h) id
    exact False.elim (out x hx y hu e)

def merge (R : Finset X) (g : R → Option X) (h : X → Option X) (y : X) :=
  if hy : y ∈ R then (g ⟨y,hy⟩).or (h y) else h y

theorem recover_matching {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W) :
    merge R (newest U R f) (earlier U f) = f := by
  funext y
  unfold merge
  split
  · simp only [newest,earlier]
    cases eq : f y with
    | none => rfl
    | some x =>
      by_cases hx : x ∈ U <;> simp [keep,hx]
  · rename_i h
    exact if_pos (no_local ok out y (.inl h))

theorem tails_newest (U R : Finset X) (f : X → Option X) :
    tails (newest U R f) ⊆ U := by
  classical
  intro x hx
  obtain ⟨y,eq⟩ := (mem_filter.mp hx).2
  exact ((keep_iff _ _ _).mp eq).2
end

variable {X : Type} [Fintype X] [DecidableEq X]

def charge (b : X → ℚ) (e : X → X → ℚ) (R : Finset X) (f : X → Option X) :=
  ∏ y ∈ R, choice b e y (f y)

theorem charge_split {E : X → X → Prop} {A U W R : Finset X} {f : X → Option X}
    (ok : admissible E (A ∪ U) (W ∪ R) f) (out : outward E U W) (dis : Disjoint W R)
    (b : X → ℚ) (e : X → X → ℚ) :
    charge b e (W ∪ R) f =
      charge b e (W ∪ residual R (newest U R f)) (earlier U f) *
        edges e R (newest U R f) := by
  have sub : residual R (newest U R f) ⊆ R := filter_subset _ _
  rw [charge,charge,prod_union dis,prod_union (Disjoint.mono_right sub dis),mul_assoc]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun y hy => ?_
    rw [earlier,if_pos (no_local ok out y (.inr hy))]
  · let p := fun y => choice b e y (earlier U f y)
    change (∏ y ∈ R, choice b e y (f y)) =
      (∏ y ∈ residual R (newest U R f), p y) * _
    rw [mul_comm,edge_product,← prod_attach]
    change (∏ y ∈ R.attach, _) = ∏ y ∈ R.attach, _
    refine prod_congr rfl fun y _ => ?_
    simp only [newest,p,earlier]
    cases eq : f y.val with
    | none => simp [choice,keep,eq]
    | some x =>
      by_cases hx : x ∈ U <;> simp [keep,hx,choice,eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
