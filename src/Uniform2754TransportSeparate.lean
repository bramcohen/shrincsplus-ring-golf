import Uniform2754TransportSum
namespace Uniform2754.Menu.Transport.Slice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 550
set_option maxRecDepth 6000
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
end Uniform2754.Menu.Transport.Slice
