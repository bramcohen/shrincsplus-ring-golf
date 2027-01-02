import Uniform2752LargeSweepResidual
import Uniform2752LargeSweepStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
open scoped Classical

def family (E : X → X → Prop) (A R : Finset X) :=
  univ.filter (admissible E A R)

def direct (E : X → X → Prop) (b : X → ℚ) (e : X → X → ℚ) (A R : Finset X) :=
  ∑ f ∈ family E A R, charge b e R f

theorem charge_nonneg {b : X → ℚ} {e : X → X → ℚ}
    (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y) (R : Finset X) (f : X → Option X) :
    0 ≤ charge b e R f := by
  refine prod_nonneg fun y _ => ?_
  cases f y with
  | none => exact hb y
  | some x => exact he x y

theorem direct_split (E : X → X → Prop) (b : X → ℚ) (v : Root X)
    (A U W R : Finset X) (hb : ∀ x, 0 ≤ b x) (out : outward E U W) (dis : Disjoint W R) :
    direct E b v.edge (A ∪ U) (W ∪ R) ≤
      ∑ g ∈ matchings R, (if tails g ⊆ U then
        direct E b v.edge A (W ∪ residual R g) else 0) * edges v.edge R g := by
  let F := family E (A ∪ U) (W ∪ R)
  let split := fun f : X → Option X => (newest U R f,earlier U f)
  let T := (matchings R) ×ˢ (univ : Finset (X → Option X))
  let w := fun p : (R → Option X) × (X → Option X) =>
    if tails p.1 ⊆ U ∧ admissible E A (W ∪ residual R p.1) p.2 then
      charge b v.edge (W ∪ residual R p.1) p.2 * edges v.edge R p.1 else 0
  have good (f) (hf : f ∈ F) : admissible E (A ∪ U) (W ∪ R) f := (mem_filter.mp hf).2
  have inv (f) (hf : f ∈ F) : merge R (split f).1 (split f).2 = f :=
    recover_matching (good f hf) out
  have inj : Set.InjOn split (↑F) := by
    intro f hf g hg eq
    exact (inv f hf).symm.trans ((congrArg (fun p => merge R p.1 p.2) eq).trans (inv g hg))
  have sub : F.image split ⊆ T := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      newest_distinct U R (good f hf).1⟩,mem_univ _⟩
  calc
    _ = ∑ p ∈ F.image split, w p := by
      rw [sum_image inj]
      refine sum_congr rfl fun f hf => ?_
      exact (charge_split (good f hf) out dis b v.edge).trans
        (if_pos ⟨tails_newest U R f,split_valid (good f hf)⟩).symm
    _ ≤ ∑ p ∈ T, w p := by
      refine sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ?_
      unfold w
      split
      · exact mul_nonneg (charge_nonneg hb v.hd _ _) (edges_nonneg v R _)
      · exact le_rfl
    _ = _ := by
      unfold T
      rw [sum_product]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : tails g ⊆ U
      · simp only [w,h,true_and,if_true,direct,family,sum_filter,sum_mul,ite_mul,zero_mul]
      · simp [w,h]
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
