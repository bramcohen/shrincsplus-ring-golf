import Uniform2754TransportSum
namespace Uniform2754.Menu.Transport.Slice
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
section
variable {D I S : Type} [Fintype D] [DecidableEq D] (z : Slice D I S)

theorem agrees {x : D → Label} (hx : x ∈ box z.t.excluded) {a : Table} :
    a ∈ z.cells x ↔ ∀ i ∈ (z.t.trace z.anchor).2,
      label (a (z.t.cell x i)) = evalTag x (z.tag i) := by
  have eq := z.t.identical hx z.good
  have same : Same (z.t.keys x) (z.t.cell x) :=
    fun i j => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have runeq : z.t.trace z.anchor = run z.t.ctrl (z.t.cell x)
      (Transport.visibleAt (z.t.cell x) (output z.hidden) (z.table x)) z.t.fuel z.t.start [] := by
    have v : z.t.trace z.anchor =
        run z.t.ctrl (z.t.cell x) (z.t.visible x) z.t.fuel z.t.start [] :=
      eq.symm.trans (run_eq same z.t.ctrl (fun _ => rfl) _ _ _)
    refine v.trans (on_read _ _ _ _ _ ?_)
    rw [←v]
    intro i hi
    rw [z.visibleAt x hx i hi,Transport.visibleAt,z.matchAt x hx i hi]
  have k := first_reads z.t.ctrl (z.t.cell x) (output z.hidden) (z.table x) z.t.fuel z.t.start []
  rw [←runeq,show keysOf (z.t.cell x) [] = ∅ by simp [keysOf],empty_union] at k
  simp only [cells,Reduced.histories,mem_filter,mem_univ,true_and,Reduced.replay,←k,
    keysOf,List.mem_toFinset,List.mem_map]
  constructor
  · intro h i hi
    exact (h _ ⟨i,hi,rfl⟩).symm.trans (z.matchAt x hx i hi)
  · intro h _ hm
    obtain ⟨i,hi,rfl⟩ := hm
    exact (z.matchAt x hx i hi).trans (h i hi).symm

/-- A contradiction at one common first-read cell suffices, even when
later physical keys differ. -/
def conflict (x : D → Label) (u : Slice D I S) (y : D → Label) :=
  ∃ i ∈ (z.t.trace z.anchor).2, ∃ j ∈ (u.t.trace u.anchor).2,
    z.t.cell x i = u.t.cell y j ∧ evalTag x (z.tag i) ≠ evalTag y (u.tag j)

set_option linter.constructorNameAsVariable false in
theorem separate {x : D → Label} {u : Slice D I S} {y : D → Label}
    (hx : x ∈ box z.t.excluded) (hy : y ∈ box u.t.excluded)
    (h : z.conflict x u y) : Disjoint (z.cells x) (u.cells y) := by
  obtain ⟨i,hi,j,hj,e,ne⟩ := h
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  rw [z.agrees hx] at ha
  rw [u.agrees hy] at hb
  apply ne
  rw [←ha i hi,←hb j hj,e]

#print axioms separate
end

variable {D I S : Type} [Fintype D] [DecidableEq D] (z : Slice D I S)

/-- A read's physical key depends only on earlier answers and public data. -/
def Causal : Prop :=
  ∀ x ∈ box z.t.excluded, ∀ y ∈ box z.t.excluded,
    ∀ pre i post, (z.t.trace z.anchor).2 = pre ++ i :: post →
      (∀ r ∈ pre, evalTag x (z.tag r) = evalTag y (z.tag r)) →
      z.t.cell x i = z.t.cell y i

private theorem advance {A : Type} {xs : List A} (p : A → Prop)
    (h : ∀ pre i post, xs = pre ++ i :: post → (∀ r ∈ pre, p r) → p i) :
    ∀ i ∈ xs, p i := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have hj := h [] j js rfl (by simp)
    have tail : ∀ i ∈ js, p i := by
      apply ih
      intro pre i post e hh
      apply h (j :: pre) i post (by simp [e])
      simpa using And.intro hj hh
    simpa using And.intro hj tail

theorem diff (order : z.Causal) {x y : D → Label} (hx : x ∈ box z.t.excluded)
    (hy : y ∈ box z.t.excluded) (ne : x ≠ y) : z.conflict x z y := by
  by_contra h
  have eq : ∀ i ∈ (z.t.trace z.anchor).2, evalTag x (z.tag i) = evalTag y (z.tag i) := by
    apply advance
    intro pre i post e agree
    have hi : i ∈ (z.t.trace z.anchor).2 := by rw [e]; simp
    exact of_not_not (fun d => h ⟨i,hi,i,hi,order x hx y hy pre i post e agree,d⟩)
  apply ne
  funext j
  have hj : Sum.inr j ∈ ((z.t.trace z.anchor).2.map z.tag) :=
    z.layout.mem_iff.mpr (by simp)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hj
  have same := eq i hi
  rw [he] at same
  exact same

theorem apart (order : z.Causal) :
    Set.PairwiseDisjoint (↑(box z.t.excluded)) z.cells := by
  intro x hx y hy ne
  exact z.separate hx hy (z.diff order hx hy ne)

#print axioms apart
end
end Uniform2754.Menu.Transport.Slice
