import Uniform2752InteriorJointArrivalStart

/-! JointLiveRows2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section
variable {k : Fin 3} {q : ℕ}

def PhysicalTests (S : Source k q) (c : Case) (l : Ledger) (phys : PhysicalRow)
    (g : Program State) (b : ℕ) (s : State) : Prop :=
  (∀ y, g.w b s y = 0) ∨
    if b = c.2.2/4 then
      ∀ fi ∈ (Dated.matrixBlock c (l.data q c) b).flags,
        (addr b s).flag = fi.f → Nonempty (FirstWitness S c l phys g b s fi)
    else
      ∃ v, RowCost S c phys b s (addr b s).change v ∧
        ∀ y, g.w b s y ≤ scale b s.2.2.1.val * v y

theorem liveRows (lo : 4 ≤ q) (hi : q ≤ 28) (c : Case) (l : Ledger)
    (ops : ForcedOps k l) (pick : Trace11 → ℕ) (phys : PhysicalRow) (g : Program State)
    (tests : ∀ t, fixedLive k q lo hi c pick t → ∀ i : Fin 11,
      PhysicalTests (varyingSource k q lo hi (traceMenu k q lo hi c pick)) c l
        phys g i.val (enter t i)) :
    ∀ t, fixedLive k q lo hi c pick t → ∀ i : Fin 11,
      Dispatch (varyingSource k q lo hi (traceMenu k q lo hi c pick)) c l.base l.menu
        phys g i.val (enter t i) := by
  intro t ht i
  let v := traceMenu k q lo hi c pick
  let S := varyingSource k q lo hi v
  have live : EdgeLive (supported S.family c) i.val (enter t i) (t.2 i) :=
    ⟨t,(traceSupported (k := k) lo hi c pick t).mpr ht,i,rfl,rfl,rfl⟩
  rcases tests t ht i with dead|active
  · exact Or.inl dead
  split at active
  · exact firstDispatch S c l phys g _ _ (by assumption) active
  · rename_i ord
    obtain ⟨y,date,_,_⟩ := edgeCodes S c _ _ _ live
    have small : c.2.2+6 < 44 := by have := y.date.isLt; omega
    obtain ⟨u,cost,bound⟩ := active
    exact ordinaryDispatch S c l phys g _ _ _ ord small live
      (liveWindow lo hi v c l ops _ _ _ live) u cost bound

#print axioms liveRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
