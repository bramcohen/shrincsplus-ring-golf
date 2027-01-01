import Uniform2752InteriorJointTokenLive

/-! JointPhysicalRank2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Contacts.Cover Paths Batch
open Uniform2752InteriorBandCore.Exact (rankAtom rankBit live)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
theorem atomLogic (active bit : Bool) (x y : Nat) (P Q : Prop)
    (a : active = true ↔ P) (b : P → (bit = false ↔ Q)) :
    (!active || (!bit && decide (y < x))) = true ↔ ¬ (P ∧ (¬ Q ∨ x ≤ y)) := by
  cases active <;> cases bit <;> simp_all <;> omega
#print axioms atomLogic

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11)
local notation "T" => 4*b.val
local notation "B" => BlockNames k a r T
local notation "lab" => blockLabel k a r T
local notation "born" => bornAt k a r T

def observed (u : B) (w : Fin 16) :=
  rankAtom b.val ((splitRanks r.2).1 b) ((splitRanks (a (lab u)).2).1 b) (born u) w

theorem tokenBit (u : B) (w : Fin 16) (hw : Padded k a r T u w) (j : Fin 4) :
    (observed k a r b u w).1.val.testBit j.val = true ↔
      ¬ Resolves (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
        (Event.digits r) (T+j.val) (lab u) := by
  have day : (T+j.val)/4 = b.val := by omega
  have center (l : Fin q) : l ∈ centersAt k a r (T+j.val) ↔
      (Event.tapes k a).pos l (T+j.val) = (Event.path k r).site (T+j.val) := by
    simp only [centersAt,mem_filter,mem_univ,true_and,Fin.ext_iff] <;> rfl
  unfold observed
  rw [rankBit]
  unfold Uniform2752InteriorBandCore.Exact.unresolved Resolves
  simp only [Function.comp_apply,Event.digits,ordinaryAt _ _ b day]
  apply atomLogic
  · exact (liveCenter k a r T u w hw j.val j.isLt.le).trans (center _)
  intro pos
  exact hw j.val j.isLt ((center _).mpr pos)

theorem centerToken (j : ℕ) (hj : j ≤ 4) (l : Fin q)
    (h : l ∈ centersAt k a r (T+j)) : ∃ u : B, lab u = l := by
  apply (blockRange k a r T l).mpr
  rcases mem_union.mp ((insideBlock k a r T j hj l).mp h).1 with start|later
  · exact mem_union_left _ start
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp later
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le hj),mem⟩)

theorem physicalRank (w : B → Fin 16) (hw : ∀ u, Padded k a r T u (w u)) (j : Fin 4) :
    (physicalMask k a r b).val.testBit j.val = true ↔
      ∀ u, (observed k a r b u (w u)).1.val.testBit j.val = true := by
  rw [physicalBit]
  unfold unresolved
  rw [decide_eq_true_eq]
  constructor
  · intro h u
    exact (tokenBit k a r b u _ (hw u) j).mpr fun hit => h ⟨_,hit⟩
  rintro h ⟨l,hit⟩
  have mem : l ∈ centersAt k a r (T+j.val) :=
    mem_filter.mpr ⟨mem_univ _,congrArg Fin.val hit.1⟩
  obtain ⟨u,rfl⟩ := centerToken k a r b j.val j.isLt.le l mem
  exact (tokenBit k a r b u _ (hw u) j).mp (h u) hit

theorem physicalEnd (u : B) (w : Fin 16) (hw : Padded k a r T u w) :
    (observed k a r b u w).2.1 = 1 ↔ lab u ∈ centersAt k a r (T+4) := by
  rw [← liveCenter k a r T u w hw 4 le_rfl]
  change (live (born u) w 4).toNat = 1 ↔ _
  cases live (born u) w 4 <;> decide

#print axioms tokenBit
#print axioms centerToken
#print axioms physicalRank
#print axioms physicalEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
