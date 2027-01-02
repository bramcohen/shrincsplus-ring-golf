import SymIrAbbrev2752
import SignRingChain2752

/-! The branch at a column selects a fresh seed or loads the two
child slots modulo 2,049. Both paths converge at the chain test. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState}

abbrev enter.res : Result :=
  ⟨⟨{ RegFile.init with r4 := (bA (bL (eR .x22) (eC 14)) (eR .x27)) }, [], []⟩, (.ite .eq (eR .x31) (eC 0) (eC 0x6b6c) (eC 0x6b08)), .branch, 3, 3⟩
theorem enter : (symRun {} (part 91 3) (pc 91) 3) = some enter.res := by rfl
abbrev left.res : Result :=
  let e0 := (bL (eR .x22) (eC 1))
  ⟨⟨{ RegFile.init with r6 := e0 }, [], []⟩, (.ite .ltu e0 (eR .x23) (eC 0x6b78) (eC 0x6b74)), .branch, 2, 2⟩
theorem left : (symRun {} (part 119 2) (pc 119) 2) = some left.res := by rfl
abbrev cutLeft.res : Result :=
  ⟨⟨{ RegFile.init with r6 := (bS (eR .x6) (eR .x23)) }, [], []⟩, (eC 0x6b78), .fuel, 1, 1⟩
theorem cutLeft : (symRun {} (part 121 1) (pc 121) 1) = some cutLeft.res := by rfl
abbrev right.res : Result :=
  let e0 := (bA (eR .x6) (eC 1))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .ltu e0 (eR .x23) (eC 0x6b84) (eC 0x6b80)), .branch, 2, 2⟩
theorem right : (symRun {} (part 122 2) (pc 122) 2) = some right.res := by rfl
abbrev cutRight.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (bS (eR .x7) (eR .x23)) }, [], []⟩, (eC 0x6b84), .fuel, 1, 1⟩
theorem cutRight : (symRun {} (part 124 1) (pc 124) 1) = some cutRight.res := by rfl
abbrev gather.res : Result :=
  let e0 := (bL (eR .x6) (eC 5))
  let e1 := (bA (eR .x19) e0)
  let e2 := (bL (eR .x7) (eC 5))
  let e3 := (bA (eR .x19) e2)
  ⟨⟨{ RegFile.init with r6 := e1, r7 := e3, r13 := (.ld e1), r14 := (.ld (bA e1 (eC 8))), r15 := (.ld (bA e1 (eC 16))), r16 := (.ld e3), r17 := (.ld (bA e3 (eC 8))), r18 := (.ld (bA e3 (eC 16))), r28 := (bA (eR .x4) (eR .x24)) }, [], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some e1), 16#64⟩ 8, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (eC 0x6bb0), .fuel, 11, 11⟩
theorem gather : (symRun {} (part 125 11) (pc 125) 11) = some gather.res := by rfl

def reduce (v : Word) := if v.ult 2049#64 then v else v-2049#64

private theorem norm {z : Nat} (lt : z < 4098) : reduce (w z) = w (z%2049) := by
  apply BitVec.eq_of_toNat_eq
  simp only [reduce,w,BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat]
  split
  · rw [BitVec.toNat_ofNat];omega
  · rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

private theorem first (hp : s.pc = pc 119) (m : s.getReg .x23 = 2049#64) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 122 ∧
      t.getReg .x6 = reduce (s.getReg .x22 <<< (1:Nat)) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Hold s t := by
  have a := symRun_sound left (here 119 2 (by decide)) s hp True.intro
  have p : (left.res.toState s).pc =
      if (s.getReg .x22 <<< (1:Nat)).ult (s.getReg .x23) then pc 122 else pc 121 := rfl
  rw [m] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,a,p,rfl,rfl,SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  next e =>
    rw [if_neg e] at p
    have d := symRun_sound cutLeft (here 121 1 (by decide)) _ p True.intro
    refine ⟨_,_,a.trans d,rfl,?_,rfl,?_,fun _ _ => rfl⟩
    · change (s.getReg .x22 <<< (1:Nat)) - s.getReg .x23 = _
      rw [m]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl

private theorem second (hp : s.pc = pc 122) (m : s.getReg .x23 = 2049#64) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 125 ∧
      t.getReg .x7 = reduce (s.getReg .x6 + 1) ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x4 = s.getReg .x4 ∧ Hold s t := by
  have a := symRun_sound right (here 122 2 (by decide)) s hp True.intro
  have p : (right.res.toState s).pc =
      if (s.getReg .x6 + 1).ult (s.getReg .x23) then pc 125 else pc 124 := rfl
  rw [m] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,a,p,rfl,rfl,rfl,SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  next e =>
    rw [if_neg e] at p
    have d := symRun_sound cutRight (here 124 1 (by decide)) _ p True.intro
    refine ⟨_,_,a.trans d,rfl,?_,rfl,rfl,?_,fun _ _ => rfl⟩
    · change (s.getReg .x6 + 1) - s.getReg .x23 = _
      rw [m]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl

def Buffer (a : Word) := 0xa8000 ≤ a.toNat ∧ a.toNat ≤ 0xb8020 ∧ a.toNat%8 = 0

theorem Buffer.room {a : Word} (ok : Buffer a) {i : Nat} (hi : i < 2049) :
    Room (a + (w i <<< (5:Nat))) := by
  unfold Buffer at ok
  rw [w_shl]
  simp only [Room, BitVec.toNat_add,w,BitVec.toNat_ofNat]
  omega

theorem children (hp : s.pc = pc 119) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) {i : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 136 ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x4 + s.getReg .x24 ∧ Hold s t := by
  obtain ⟨u,_,a,pu,l,xu,au⟩ := first hp m
  obtain ⟨v,_,d,pv,r,f,xv,av⟩ := second pu ((au.reg _ (by decide)).trans m)
  have hold := au.trans av
  have lo : v.getReg .x6 = w (2*i%2049) := by
    rw [f,l,ix,w_shl,pow_one,Nat.mul_comm,norm (by omega)]
  have hi' : v.getReg .x7 = w ((2*i+1)%2049) := by
    rw [r,← f,lo]
    change reduce (w _ + w 1) = _
    rw [w_add,norm (by omega),show (2*i%2049+1)%2049 = (2*i+1)%2049 by omega]
  have src' : Buffer (v.getReg .x19) := by rw [hold.reg _ (by decide)]; exact src
  have g := symRun_sound gather (here 125 11 (by decide)) v pv (by
    simp only [Result.obligs,gather.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64).toNat%64 = 5 from rfl,lo,hi']
    repeat' first | apply And.intro | exact (src'.room (by omega)).valid _ (by decide) (by decide))
  refine ⟨_,_,(a.trans d).trans g,rfl,xv.trans xu,?_,hold.trans
    ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩⟩
  change v.getReg .x4 + v.getReg .x24 = _
  rw [xv,xu,hold.reg _ (by decide)]

theorem body (h : Hash) (hp : s.pc = pc 91) (p : Port s) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) (slot : Room (s.getReg .x30))
    {i base n : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i)
    (start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = w base)
    (fit : base+256*n < 2^64)
    (choice : if s.getReg .x31 = 0 then s.getReg .x24 = w (256*n) else n = 35) :
    ∃ t, Run h s t (1+n) ∧ t.pc = pc 203 ∧ Hold s t := by
  have a := symRun_sound enter (here 91 3 (by decide)) s hp True.intro
  let u := enter.res.toState s
  have au : Hold s u := ⟨SymState.regsPreserved rfl _ _, fun _ _ => rfl⟩
  have pu : u.pc = if (s.getReg .x31 == 0) then pc 119 else pc 94 := rfl
  have xu : u.getReg .x4 = w base := start
  have firstCall : ∃ v, Run h s v 1 ∧ Hold s v ∧ v.pc = pc 193 ∧
      v.getReg .x4 = w base ∧ v.getReg .x28 = w (base+256*n) := by
    simp only [beq_iff_eq] at pu
    split at choice
    next z =>
      obtain ⟨v,_,d,pv,xv,yv,av⟩ := children (pu.trans (if_pos z)) m src hi ix
      obtain ⟨t,b,bt⟩ := pair_call pv (av.port (au.port p)) h
      refine ⟨_,(Run.steps (a.trans d)).trans b,(au.trans av).trans bt.toHold,bt.next,
        bt.base.trans (xv.trans xu),?_⟩
      rw [bt.tag,yv,xu]
      change w base + s.getReg .x24 = _
      rw [choice,w_add]
    next z =>
      obtain ⟨v,b,bv⟩ := seed_call (pu.trans (if_neg z)) (au.port p) h
      refine ⟨_,(Run.steps a).trans b,au.trans bv.toHold,bv.next,bv.base.trans xu,?_⟩
      rw [bv.tag,xu,w_add,choice]
  obtain ⟨v,b,g,pv,xv,yv⟩ := firstCall
  have ok : Room (v.getReg .x30) := by rw [g.reg _ (by decide)]; exact slot
  obtain ⟨t,c,pt,f⟩ := chain h pv (g.port p) ok fit xv yv
  exact ⟨_,b.trans c,pt,g.trans f⟩

#print axioms children
#print axioms body
end Alias29.U2752.Signer.Scan.RingRows
