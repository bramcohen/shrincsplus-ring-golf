import SignLogCapWalkSlots2752
import SignLogCapChildUsed2752

/-! Occupancy for the physical walk, including a partially filled
row. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
open LogHeads.Bucket.Site.ChildInsert (Layout Retained)
open LogHeads.Bucket.Site.ChildInsert.Layout (bump)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {H i : Nat} {L : Layout H} {c depth : Nat → Nat} {z : Word} {s t : MachineState}

def AtDepth (L : Layout H) (c depth : Nat → Nat) (d : Nat) (x : Word) : Prop :=
  ∃ k j, 2 ≤ k ∧ j < c k ∧ j < L.cap k ∧ x.toNat = L.slot k j ∧ depth k = d

theorem AtDepth.used {x : Word} {d : Nat} (a : AtDepth L c depth d x) : L.used c x := by
  obtain ⟨k,j,lo,hj,lim,pos,_⟩ := a
  exact ⟨k,j,lo,hj,lim,pos⟩

theorem AtDepth.extend {x : Word} {d : Nat} (a : AtDepth L c depth d x) (i : Nat) :
    AtDepth L (bump c i) depth d x := by
  obtain ⟨k,j,lo,hj,lim,pos,level⟩ := a
  exact ⟨k,j,lo,lt_of_lt_of_le hj (Nat.le_add_right _ _),lim,pos,level⟩

theorem AtDepth.split {x : Word} {d : Nat} (a : AtDepth L (bump c i) depth d x)
    (pos : z.toNat = L.slot i (c i)) : AtDepth L c depth d x ∨ d = depth i ∧ x = z := by
  obtain ⟨k,j,lo,hj,lim,eq,level⟩ := a
  by_cases h : j < c k
  · exact .inl ⟨k,j,lo,h,lim,eq,level⟩
  unfold bump at hj
  split at hj
  · next same =>
      subst k
      rw [show j = c i by omega] at eq
      exact .inr ⟨level.symm,BitVec.eq_of_toNat_eq (eq.trans pos.symm)⟩
  · omega

theorem Slots.empty (L : Layout H) (depth : Nat → Nat) (s : MachineState) :
    Slots (AtDepth L (fun _ => 0) depth) s := by
  constructor <;> rintro _ _ ⟨_,_,_,lt,_⟩ <;> exact False.elim (Nat.not_lt_zero _ lt)

theorem Slots.bumpAt (a : Slots (AtDepth L c depth) s) (keep : Retained s t)
    (lo : 2 ≤ i) (room : c i < L.cap i) (pos : z.toNat = L.slot i (c i))
    (pair : ∀ x, L.used c x → t.getMem (x+16) = s.getMem (x+16))
    (height : t.getMem 4376 = s.getMem 4376)
    (fresh : ChildrenAt (AtDepth L (bump c i) depth) t z (depth i)) :
    Slots (AtDepth L (bump c i) depth) t :=
  a.append keep (fun _ x h => pair x h.used) (fun _ _ h => h.extend i)
    (fun _ _ h => h.split pos) height (L.pool.entry z ⟨i,c i,lo,room,pos⟩) fresh

#print axioms Slots.empty
#print axioms Slots.bumpAt
end Alias29.U2752.LogCap.OwnerWalk
