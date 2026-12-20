import Uniform2754IncompleteWaveTransition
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
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.IncompleteSlots (SPoly monsOf)

theorem memMons (P : SPoly) (cap a : ℕ) (v : Mon) :
    v ∈ monsOf P cap a ↔ v.j ≤ cap-a ∧ v.l ≤ v.j ∧ v.e ≤ v.j ∧
      P v.j v.l v.e ≠ 0 ∧ v.w = P v.j v.l v.e := by
  simp only [monsOf,List.mem_flatMap,List.mem_range,List.mem_filterMap,Nat.lt_succ_iff]
  constructor
  · rintro ⟨j,hj,l,hl,e,he,m⟩
    split at m
    · contradiction
    rename_i pos
    obtain rfl := Option.some.inj m
    exact ⟨hj,hl,he,pos,rfl⟩
  rintro ⟨hj,hl,he,pos,w⟩
  refine ⟨v.j,hj,v.l,hl,v.e,he,?_⟩
  rw [if_neg pos,←w]

theorem repairMassEq (P : SPoly) (cap a : ℕ) (v : Mon) (m : v ∈ monsOf P cap a)
    (E F : Finset (Fin n)) (he : E.card = v.e) (hf : F.card = v.j-v.e) :
    repairMass v = labeled P E.card F.card v.l := by
  obtain ⟨_,_,le,_,w⟩ := (memMons P cap a v).mp m
  rw [repairMass,labeled,he,hf,Nat.add_sub_of_le le,w]

#print axioms memMons
#print axioms repairMassEq
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
