import Uniform2752JoinTipSend

/-! The label half of the last word must stay zero at a leaf. The
upper half (TWIN) is already covered by JoinExtend.Records. The lower half is
used by a later parent comparison. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open TopHash (start slot)
open TopBatch (read)
open HT3.Matched (Table old)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

def Labels (s : MachineState) (n : Nat) :=
  ∀ i < n, extractWord32 (s.getMem (old s i+24)) 0 = 0

variable {s t : MachineState} {d n cap j : Nat} {q : Hash} {l : Layer}
  {T : Tree} {f : Tree.Prepare}

theorem Labels.more (prev : Labels s n) (h : Table s n 1) (o : Result l s t n) :
    Labels t (n+1) := by
  intro i hi
  have addr : old t i = old s i := by rw [old,o.startEq];rfl
  rw [addr]
  by_cases lt : i < n
  · rw [JoinExtend.old_cell h o.keep lt 24 (by decide),prev i lt]
  · have endSlot : old s i = TopHash.slot s := by
      apply BitVec.eq_of_toNat_eq
      have count := h.count
      have bound := (TopHash.slot s).isLt
      rw [old,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    rw [endSlot,o.label]

theorem Labels.sent (labels : Labels s n) (b : Buffer s n d) (out : Sent l s t n d) :
    ∀ i < n, read t ((start s).toNat+32*i+24) = 0 := by
  intro i hi
  have lo := b.before
  have room := b.room
  have limit := b.limit
  have al := b.aligned
  have addr : (old s i).toNat = (start s).toNat+32*i := by
    rw [old,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have plus : (old s i+24).toNat = (old s i).toNat+24 := by
    rw [BitVec.toNat_add_of_lt (by change (old s i).toNat+24 < 2^64;omega)];rfl
  rw [← addr,read_word t _ (by omega)]
  change ((extractWord32 (t.getMem (old s i+24)) 0).zeroExtend 64).toNat = 0
  rw [out.mem _ (.inr (by omega)) (.inl (by omega)),labels i hi]
  rfl

theorem fill {n : Nat} {s : MachineState} (hl : T.layer = layer l)
    (shape : fits T.layer j (.leaf cap) = true)
    (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) (labels : Labels s n) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧ Preserved s t ∧
      Live T f q l j cap cap t ∧ Labels t cap := by
  by_cases room : n < cap
  · have h := r.space room
    obtain ⟨u,path,out,list⟩ := dispatch hl shape unique room r.pc r.layout.nonroot
      (by simp [r.full,room]) r.layout.leaf r.layout.ready h r.input r.records
    have live := r.more room out list
    obtain ⟨t,tail,keep,last,ok⟩ := fill hl shape unique live room (labels.more h out)
    have bound : (TopHash.slot u).toNat ≤ (TopHash.slot t).toNat := by
      rw [← live.count,← last.count,keep.startEq]
      omega
    refine ⟨t,?_,Preserved.push out keep bound,last,ok⟩
    rw [show cap-n = 1+(cap-(n+1)) by omega,Nat.add_mul,Nat.one_mul]
    exact path.trans tail
  · have eq : n = cap := by omega
    subst n
    rw [Nat.sub_self,Nat.zero_mul]
    exact ⟨s,.steps (Steps.refl _),⟨rfl,fun _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl⟩,r,labels⟩
termination_by cap-n
decreasing_by omega

#print axioms fill
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
