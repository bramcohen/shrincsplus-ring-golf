import Uniform2754IncompleteWaveLegSets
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
open _root_.Uniform2754.IncompleteRows (blocks)
open _root_.Uniform2754.IncompleteBlockFold (Cut)
namespace Leg
variable (l : Leg n) {B : ℕ}

def state (B : ℕ) : Cut :=
  entryState l.early.card l.late.card (l.u.centers.card,(l.oldest B).card)

theorem ownerCount : l.u.owners.card = l.u.centers.card + l.u.fresh.card := by
  rw [←l.u.split.1,card_union_of_disjoint l.u.split.2]

theorem targetEq (ok : l.Valid B) :
    _root_.Uniform2754.IncompleteBlockFold.target (blocks B) l.u.centers.card l.c.O.card
      (l.index B).v l.c.X.card l.c.kept.card 0 = l.state B := by
  have m : (blocks B).merge = (if B = 28 then false else true) := by
    unfold blocks
    split <;> rfl
  have e : l.early.card = l.u.owners.card + (l.z.part true).card := by
    rw [l.earlyEq,l.owners,card_union_of_disjoint (l.separate.mono_right (l.z.subNames true))]
  have f : l.late.card = (l.z.part false).card + (l.c.X.card + l.c.kept.card) := by
    rw [late,card_union_of_disjoint l.lateSplit.1,card_union_of_disjoint l.lateSplit.2]
  have w := Slip.sizeParts (l.u.free ok.choice).2
  have j : (l.index B).v.j = l.z.names.card := rfl
  have a : (l.index B).v.e = (l.z.part true).card := rfl
  rw [state,entryState,_root_.Uniform2754.IncompleteBlockFold.target,m,e,f,j,a,l.owners,
    w,l.ownerCount,oldest]
  split <;> simp only [Bool.false_eq_true,if_false,if_true,card_empty] <;> congr 1 <;> omega

theorem entered (branch : B = 28 ∨ B = 32) (small : n ≤ 28) (ok : l.Valid B)
    (pos : l.z.fixed l.c.reused ≠ 0) :
    EntryFits B l.early l.late (l.index B) l.u l.z l.c.reused l.c.ordinary (l.oldest B) := by
  have cap : (blocks B).cap = 29 := by unfold blocks; split <;> rfl
  have le (s : Finset (Fin n)) : s.card ∈ range ((blocks B).cap+1) := by
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    rw [cap,mem_range]
    omega
  have em : eligible (blocks B) (l.group B) (l.state B) l.u.owners.card (l.index B).v
      l.c.X.card l.c.kept.card := by
    have hk : l.u.centers.card ≤ l.c.O.card := by rw [l.owners,l.ownerCount]; omega
    have h := l.c.eligibleAt (blocks B) (l.group B) small (by omega)
      (l.groupRange B small).2 _ hk (l.index B).v (congrArg Finset.card l.repairs.symm) rfl
    rw [l.targetEq ok,l.owners] at h
    exact h
  refine ⟨subset_union_left,l.oldestSub B,?_,?_⟩
  · refine ⟨?_,le l.u.owners,mem_range.mpr ok.stage.bound,l.monMem small ok pos,le l.c.X,le l.c.kept,em,?_,?_,?_,?_⟩
    · change bandGroup B l.c.Z.card ∈ (blocks B).groups
      rcases branch with rfl|rfl
      · exact bandMem 28 l.c.Z.card
      exact bandMem 32 l.c.Z.card
    · apply mem_powersetCard.mpr
      rw [early,union_sdiff_cancel_left l.earlySplit.1]
      exact ⟨subset_union_right,rfl⟩
    · apply mem_powersetCard.mpr
      rw [l.lowEq]
      refine ⟨subset_union_left,?_⟩
      change (l.z.part false).card = l.z.names.card - (l.z.part true).card
      rw [Slip.sizeParts (l.u.free ok.choice).2,Nat.add_sub_cancel_left]
    · refine mem_powersetCard.mpr ⟨?_,rfl⟩
      rw [l.lowEq]
      intro i hi
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_union_left _ hi),
        fun h => disjoint_left.mp l.lateSplit.1 h (mem_union_left _ hi)⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card
      (show l.u.survivors ⊆ l.u.owners from filter_subset _ _)))
  exact ⟨⟨ok.stage,rfl,l.freshEq.symm,rfl,rfl,rfl,rfl⟩,ok.choice,rfl,rfl,
    mem_powersetCard.mpr ⟨l.repairSub,rfl⟩,l.ordinarySub⟩

#print axioms entered
end Leg
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
