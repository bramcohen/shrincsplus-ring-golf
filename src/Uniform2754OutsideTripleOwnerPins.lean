import Uniform2754OutsideTripleInteriorMark
import Uniform2754OutsideTripleFutureTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor Paths Window
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n}

def three (j : ℕ) (v : Names n) : List (Mark n) :=
  [⟨j,v.2 0,Triple.far v.1,0⟩,⟨j,v.2 1,1,1⟩,⟨j,v.2 2,Triple.near v.1,2^Triple.near v.1⟩]

theorem admissible (v : Names n) (hj : j ≤ 27) :
    ∀ m ∈ three j v, valid m ∧ m.u = j := by
  have l := (shapes v.1).1
  have u := (shapes v.1).2.1
  simp [three,valid,hj,l,u]

theorem fromPins {v : Names n} (hj : j ≤ 27) (h : pins j k a r v) :
    cost k r (three j v) a = 1 := by
  have l := (shapes v.1).1
  have u := (shapes v.1).2.1
  have g := (serves_iff k r a).mpr h.1.1.1.2
  unfold cost Masks.ind
  rw [if_pos]
  refine ⟨g,?_⟩
  simp only [holds,three,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  refine ⟨⟨by dsimp;omega,originAge h.2.1,?_⟩,
    ⟨by dsimp;omega,originAge h.2.2.1,?_⟩,⟨by dsimp;omega,originAge h.2.2.2,?_⟩⟩
  · simpa only [Nat.cast_zero] using! h.2.1.2.2
  · simpa only [Nat.cast_one] using! h.2.2.1.2.2
  · simpa only [Nat.cast_pow,Nat.cast_ofNat,size] using! h.2.2.2.2.2

theorem belowBooked (v : Names n) (a : Bucket n) :
    cost k r (three j v) a ≤ booked k j r v a := by
  unfold cost
  by_cases z : serves k r (tag k ∘ a) ∧ holds k r (three j v) a
  · have paid : ∀ i, assigned k j r v i (a i) := by
      have h := z.2
      simp only [holds,three,List.forall_mem_cons] at h
      intro i
      refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩ <;> subst i
      · refine ⟨le_rfl,by unfold size; positivity,?_⟩
        simpa only [Nat.cast_zero] using! h.1.2.2
      · refine ⟨by decide,by decide,?_⟩
        simpa only [Nat.cast_one] using! h.2.1.2.2
      · refine ⟨by unfold size; positivity,le_rfl,?_⟩
        simpa only [Nat.cast_pow,Nat.cast_ofNat,size] using! h.2.2.1.2.2
    unfold booked Masks.ind
    rw [if_pos z,if_pos (And.intro paid z.1)]
  rw [Masks.ind,if_neg z]
  exact indNN _

#print axioms fromPins
#print axioms belowBooked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
