import Uniform2754IncompleteWaveLeg
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
namespace Leg
variable (l : Leg n)

theorem earlyEq : l.early = l.c.O ∪ l.z.part true := by
  rw [early,←union_assoc,l.u.split.1,l.owners]

theorem separate : Disjoint l.u.owners l.z.names := by
  rw [←l.owners,←l.repairs]
  exact l.c.sep

theorem earlySplit :
    Disjoint l.u.centers (l.u.fresh ∪ l.z.part true) ∧
    Disjoint l.u.fresh (l.z.part true) := by
  have d := l.separate.mono_right (l.z.subNames true)
  rw [←l.u.split.1,disjoint_union_left] at d
  exact ⟨disjoint_union_right.mpr ⟨l.u.split.2,d.1⟩,d.2⟩

theorem freshEq : (l.early \ l.u.centers) \ l.z.part true = l.u.fresh := by
  rw [early,union_sdiff_cancel_left l.earlySplit.1,union_comm,
    union_sdiff_cancel_left l.earlySplit.2.symm]

theorem laterFree : Disjoint (l.c.O ∪ l.z.names) (l.c.X ∪ l.c.kept) := by
  rw [←l.repairs]
  exact disjoint_union_right.mpr ⟨l.c.fresh,disjoint_sdiff⟩

theorem lateSplit :
    Disjoint (l.z.part false) (l.c.X ∪ l.c.kept) ∧ Disjoint l.c.X l.c.kept :=
  ⟨l.laterFree.mono_left ((l.z.subNames false).trans subset_union_right),
    l.c.later.mono_right sdiff_subset⟩

theorem disjoint {B : ℕ} (ok : l.Valid B) : Disjoint l.early l.late := by
  rw [l.earlyEq,late]
  have d := l.c.sep
  rw [l.repairs] at d
  exact disjoint_union_right.mpr
    ⟨disjoint_union_left.mpr
      ⟨d.mono_right (l.z.subNames false),Slip.apartParts (l.u.free ok.choice).2⟩,
      l.laterFree.mono_left (union_subset_union (Subset.refl _) (l.z.subNames true))⟩

theorem total : l.early ∪ l.late = (l.c.O ∪ l.c.W) ∪ (l.c.X ∪ l.c.Z) := by
  rw [l.earlyEq,late,←union_assoc,union_assoc l.c.O,l.z.parts,←l.repairs]
  ext
  simp only [Transfer.kept,mem_union,mem_sdiff]
  tauto

theorem recover :
    l.c.Z = ((l.late \ l.z.part false) \ l.c.X) ∪ (l.c.reused ∪ l.c.ordinary) := by
  rw [late,union_sdiff_cancel_left l.lateSplit.1,union_sdiff_cancel_left l.lateSplit.2]
  exact l.c.decomp

theorem oldestSub (B : ℕ) : l.oldest B ⊆ l.late := by
  unfold oldest
  split
  · exact Subset.trans subset_union_right subset_union_right
  exact empty_subset _

theorem lowEq (B : ℕ) :
    l.late \ l.oldest B = l.z.part false ∪ (l.c.X ∪ (if B = 28 then ∅ else l.c.kept)) := by
  by_cases h : B = 28
  · have d := (disjoint_union_right.mp l.lateSplit.1).2
    have t := disjoint_union_left.mpr ⟨d,l.lateSplit.2⟩
    rw [late,oldest,if_pos h,if_pos h,union_empty,←union_assoc,union_comm,
      union_sdiff_cancel_left t.symm]
  rw [late,oldest,if_neg h,if_neg h,sdiff_empty]

#print axioms total
#print axioms recover
#print axioms lowEq
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
