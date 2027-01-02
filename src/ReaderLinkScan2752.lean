import ReaderLinkTableBound2752

/-! ReaderLinkScan2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Coupled (Cells)
variable {F : Finset Query}

structure TableScan (F : Finset Query) (N : ℕ) where
  ask : CellTable F → Fin N → Option (Cells F)
  stable : ∀ x y i, (∀ j, j < i → ∀ q, ask x j = some q → x q = y q) → ask x i = ask y i

namespace TableScan
variable (A : TableScan F N)

def first (x : CellTable F) (i : Fin N) :=
  if ∃ j < i, A.ask x j = A.ask x i then none else A.ask x i

theorem first_iff (x : CellTable F) (i : Fin N) (q : Cells F) :
    A.first x i = some q ↔ A.ask x i = some q ∧ ∀ j < i, A.ask x j ≠ some q := by
  unfold first
  split
  · rename_i h
    obtain ⟨j,hj,e⟩ := h
    exact iff_of_false (by simp) (fun p => p.2 j hj (e.trans p.1))
  · rename_i h
    exact ⟨fun e => ⟨e, fun j hj r => h ⟨j,hj,r.trans e.symm⟩⟩, And.left⟩

theorem earliest (x : CellTable F) (i : Fin N) (q : Cells F) (at_i : A.ask x i = some q) :
    ∃ j ≤ i, A.first x j = some q := by
  let s := univ.filter fun j => A.ask x j = some q
  have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,at_i⟩
  have ne : s.Nonempty := ⟨i,hi⟩
  refine ⟨s.min' ne, s.min'_le _ hi, (A.first_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · exact (mem_filter.mp (s.min'_mem ne)).2
  · intro j hj e
    exact (not_le_of_gt hj) (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,e⟩))

def trace : TableTrace F N where
  ask := A.first
  distinct := by
    intro x i j q hi hj
    obtain ⟨ei,ni⟩ := (A.first_iff _ _ _).mp hi
    obtain ⟨ej,nj⟩ := (A.first_iff _ _ _).mp hj
    exact le_antisymm (le_of_not_gt fun h => ni j h ej) (le_of_not_gt fun h => nj i h ei)
  stable := by
    intro x y i same
    have step (k : Fin N) (hk : k ≤ i) : A.ask x k = A.ask y k := by
      refine A.stable x y k ?_
      intro j hj q e
      obtain ⟨l,hl,el⟩ := A.earliest x j q e
      exact same l (lt_of_le_of_lt hl (lt_of_lt_of_le hj hk)) q el
    have seen : (∃ j < i, A.ask x j = A.ask x i) ↔ ∃ j < i, A.ask y j = A.ask y i := by
      constructor
      · rintro ⟨j,hj,e⟩
        exact ⟨j,hj,(step j hj.le).symm.trans (e.trans (step i le_rfl))⟩
      · rintro ⟨j,hj,e⟩
        exact ⟨j,hj,(step j hj.le).trans (e.trans (step i le_rfl).symm)⟩
    unfold first
    exact if_congr seen rfl (step i le_rfl)

theorem single (R : Records) (x : CellTable F) (i : Fin N) (q : Cells F)
    (at_i : A.ask x i = some q) (paid : R.prescribed q.val = some (x q).toFin) :
    A.trace.bad R x := by
  obtain ⟨j,_,h⟩ := A.earliest x i q at_i
  exact .inl ⟨j,q.val,x q,⟨q,h,rfl,rfl⟩,paid⟩

#print axioms first_iff
#print axioms earliest
#print axioms trace
#print axioms single
end TableScan
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
