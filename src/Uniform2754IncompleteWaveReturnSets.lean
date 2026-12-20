import Uniform2754IncompleteWaveEarly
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
/-- O contains ordinary owners, I survivors, W repair labels, X and Z
the two classes of new labels in the next word. -/
structure Transfer (n : ℕ) where
  O : Finset (Fin n)
  I : Finset (Fin n)
  W : Finset (Fin n)
  X : Finset (Fin n)
  Z : Finset (Fin n)
  live : I ⊆ O
  sep : Disjoint O W
  fresh : Disjoint (O ∪ W) X
  unpaid : Disjoint I Z
  later : Disjoint X Z

namespace Transfer
variable (c : Transfer n)

def ordinary := c.Z ∩ c.O
def reused := c.Z ∩ c.W
def kept := c.Z \ (c.O ∪ c.W)

theorem departed : c.ordinary ⊆ c.O \ c.I := by
  intro a ha
  obtain ⟨z,o⟩ := mem_inter.mp ha
  exact mem_sdiff.mpr ⟨o,fun i => disjoint_left.mp c.unpaid i z⟩

theorem decomp : c.Z = c.kept ∪ (c.reused ∪ c.ordinary) := by
  ext
  simp only [kept,reused,ordinary,mem_inter,mem_sdiff,mem_union]
  tauto

theorem lateSize : c.Z.card = c.kept.card + (c.reused.card + c.ordinary.card) := by
  have d : Disjoint c.reused c.ordinary :=
    c.sep.symm.mono (inter_subset_right) (inter_subset_right)
  have e : Disjoint c.kept (c.reused ∪ c.ordinary) := by
    refine disjoint_left.mpr fun a ha hb => (mem_sdiff.mp ha).2 ?_
    rcases mem_union.mp hb with m | m
    · exact mem_union_right _ (mem_inter.mp m).2
    exact mem_union_left _ (mem_inter.mp m).2
  exact (congrArg Finset.card c.decomp).trans (by rw [card_union_of_disjoint e,card_union_of_disjoint d])

theorem capacity (small : n ≤ 28) :
    c.X.card + c.kept.card + c.W.card + c.O.card ≤ 28 := by
  have d : Disjoint (c.O ∪ c.W) c.kept := disjoint_sdiff
  have e : Disjoint ((c.O ∪ c.W) ∪ c.kept) c.X :=
    disjoint_union_left.mpr ⟨c.fresh,c.later.symm.mono_left sdiff_subset⟩
  have u := card_le_univ (((c.O ∪ c.W) ∪ c.kept) ∪ c.X)
  rw [card_union_of_disjoint e,card_union_of_disjoint d,card_union_of_disjoint c.sep,
    Fintype.card_fin] at u
  omega

#print axioms lateSize
#print axioms capacity
end Transfer
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
