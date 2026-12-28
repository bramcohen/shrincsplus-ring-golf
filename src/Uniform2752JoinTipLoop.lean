import Uniform2752JoinTipStable

/-! Complete the untouched suffix of a lower tip in mode one. A tip
which was already full does no HASH. At capacity no space hypothesis
for a further store is required. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan)
open LowerFrames (seekPC)
open TopHash (slot start)
open HT3.Matched (Table)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

structure Live (T : Tree) (f : Tree.Prepare) (q : Hash) (l : Layer)
    (j cap n : Nat) (s : MachineState) : Prop where
  pc : s.pc = seekPC l
  mode : s.getReg .x7 = 1
  layout : Layout s cap
  count : (start s).toNat + 32*n = (TopHash.slot s).toNat
  space : n < cap → Table s n 1
  input : Input s (T.producer j) (firstBody f q j n)
  records : JoinExtend.Records s ((scan T f).read (table q) j) (entries T f q j n)

structure Preserved (s t : MachineState) : Prop where
  base : t.getReg .x4 = s.getReg .x4
  regs : RegsPreserved changed s t
  startEq : start t = start s
  tree : t.getMem 0x2008 = s.getMem 0x2008
  mem : ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot t).toNat ≤ z.toNat) → t.getMem z = s.getMem z

variable {T : Tree} {f : Tree.Prepare} {q : Hash} {l : Layer} {j cap n : Nat}
  {s u t : MachineState}

theorem Preserved.push (o : Result l s u n) (k : Preserved u t)
    (le : (TopHash.slot u).toNat ≤ (TopHash.slot t).toNat) : Preserved s t := by
  refine ⟨k.base.trans o.base,fun x hx => (k.regs x hx).trans (o.regs x hx),
    k.startEq.trans o.startEq,k.tree.trans o.tree,?_⟩
  intro z hz ne gap
  have := o.endEq
  exact (k.mem z hz (by rw [o.base];exact ne) (by omega)).trans (o.keep z hz ne (by omega))

theorem Live.full (r : Live T f q l j cap n s) :
    TopSeek.full s = !decide (n < cap) := by
  have eq : TopSeek.field s 4 = TopHash.slot s := by
    change (extractWord32 (s.getMem (s.getReg .x4 + 0#64)) 1).zeroExtend 64 = _
    rw [BitVec.add_zero]; rfl
  rw [TopSeek.full,eq,BitVec.ult,r.layout.limit,← r.count]
  simp

theorem Live.more (r : Live T f q l j cap n s) (room : n < cap)
    (o : Result l s t n)
    (records : JoinExtend.Records t ((scan T f).read (table q) j) (entries T f q j (n+1))) :
    Live T f q l j cap (n+1) t := by
  have h := r.space room
  refine ⟨?_,(o.regs _ (by decide)).trans r.mode,o.layout h r.layout,o.count,
    o.space h r.layout,?_,records⟩
  · rw [o.pc,r.mode,OwnerMatched.destination,if_neg (by decide),if_pos rfl]
  · obtain ⟨a,b,c,d,e,g,i,k,m,p,v⟩ := o.input h r.layout r.input
    exact ⟨a,b,c,d,e,g,i,k,m,p,v⟩

theorem complete {n : Nat} {s : MachineState} (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (unique : Uniform2752.JoinClean.Unique T f (table q) j (.leaf cap))
    (r : Live T f q l j cap n s) (le : n ≤ cap) :
    ∃ t, Run q s t ((cap-n)*blocks l) ∧ Preserved s t ∧
      Live T f q l j cap cap t ∧ TopSeek.full t = true := by
  by_cases room : n < cap
  · have h := r.space room
    obtain ⟨u,path,out,list⟩ := dispatch hl shape unique room r.pc r.layout.nonroot
      (by simp [r.full,room]) r.layout.leaf
      r.layout.ready h r.input r.records
    have live := r.more room out list
    obtain ⟨t,tail,keep,last,full⟩ := complete hl shape unique live room
    have bound : (TopHash.slot u).toNat ≤ (TopHash.slot t).toNat := by
      rw [← live.count,← last.count,keep.startEq]
      omega
    refine ⟨t,?_,Preserved.push out keep bound,last,full⟩
    have cost : (cap-n)*blocks l = blocks l + (cap-(n+1))*blocks l := by
      rw [show cap-n = 1+(cap-(n+1)) by omega,Nat.add_mul,Nat.one_mul]
    rw [cost]
    exact path.trans tail
  · have eq : n = cap := by omega
    subst n
    rw [Nat.sub_self,Nat.zero_mul]
    exact ⟨s,.steps (Steps.refl _),⟨rfl,fun _ _ => rfl,rfl,rfl,fun _ _ _ _ => rfl⟩,
      r,by simp [r.full]⟩
termination_by cap-n
decreasing_by omega

#print axioms complete
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
