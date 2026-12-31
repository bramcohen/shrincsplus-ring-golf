import SignLogRingChain2752

/-! Charge the seed and child branches using SignRingLaunch2752. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge window)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

private theorem norm {z : Nat} (lt : z < 4098) : reduce (w z) = w (z%2049) := by
  apply BitVec.eq_of_toNat_eq
  simp only [reduce,w,BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat]
  split
  · rw [BitVec.toNat_ofNat];omega
  · rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega

private theorem first (hp : s.pc = pc 119) (m : s.getReg .x23 = 2049#64) :
    ∃ t k, Steps image s k k t ∧ k ≤ 3 ∧ t.pc = pc 122 ∧
      t.getReg .x6 = reduce (s.getReg .x22 <<< (1:Nat)) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Hold s t ∧ t.mem = s.mem ∧ t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound left (here 119 2 (by decide)) s hp True.intro
  have p : (left.res.toState s).pc =
      if (s.getReg .x22 <<< (1:Nat)).ult (s.getReg .x23) then pc 122 else pc 121 := rfl
  rw [m] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,a,by decide,p,rfl,rfl,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  next e =>
    rw [if_neg e] at p
    have d := symRun_sound cutLeft (here 121 1 (by decide)) _ p True.intro
    refine ⟨_,_,a.trans d,by decide,rfl,?_,rfl,⟨?_,fun _ _ => rfl⟩,rfl,rfl⟩
    · change (s.getReg .x22 <<< (1:Nat)) - s.getReg .x23 = _
      rw [m]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl

private theorem second (hp : s.pc = pc 122) (m : s.getReg .x23 = 2049#64) :
    ∃ t k, Steps image s k k t ∧ k ≤ 3 ∧ t.pc = pc 125 ∧
      t.getReg .x7 = reduce (s.getReg .x6 + 1) ∧ t.getReg .x6 = s.getReg .x6 ∧
      t.getReg .x4 = s.getReg .x4 ∧ Hold s t ∧ t.mem = s.mem ∧ t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound right (here 122 2 (by decide)) s hp True.intro
  have p : (right.res.toState s).pc =
      if (s.getReg .x6 + 1).ult (s.getReg .x23) then pc 125 else pc 124 := rfl
  rw [m] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,a,by decide,p,rfl,rfl,rfl,⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,rfl,rfl⟩
  next e =>
    rw [if_neg e] at p
    have d := symRun_sound cutRight (here 124 1 (by decide)) _ p True.intro
    refine ⟨_,_,a.trans d,by decide,rfl,?_,rfl,rfl,⟨?_,fun _ _ => rfl⟩,rfl,rfl⟩
    · change (s.getReg .x6 + 1) - s.getReg .x23 = _
      rw [m]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl


def source (p : Word) (i : ℕ) := p + (w i <<< (5:Nat))

structure Gathered (i : ℕ) (s t : MachineState) : Prop where
  mem : t.mem = s.mem
  radix : t.getReg .x3 = s.getReg .x3
  r13 : t.getReg .x13 = s.getMem (source (s.getReg .x19) (2*i%2049))
  r14 : t.getReg .x14 = s.getMem (source (s.getReg .x19) (2*i%2049) + 8)
  r15 : t.getReg .x15 = s.getMem (source (s.getReg .x19) (2*i%2049) + 16)
  r16 : t.getReg .x16 = s.getMem (source (s.getReg .x19) ((2*i+1)%2049))
  r17 : t.getReg .x17 = s.getMem (source (s.getReg .x19) ((2*i+1)%2049) + 8)
  r18 : t.getReg .x18 = s.getMem (source (s.getReg .x19) ((2*i+1)%2049) + 16)

theorem children_exact (hp : s.pc = pc 119) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) {i : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i) :
    ∃ t k, Steps image s k k t ∧ k ≤ 17 ∧ t.pc = pc 136 ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x4 + s.getReg .x24 ∧ Hold s t ∧ Gathered i s t := by
  obtain ⟨u,ka,a,la,pu,l,xu,au,mu,ru⟩ := first hp m
  obtain ⟨v,kd,d,ld,pv,r,f,xv,av,mv,rv⟩ := second pu ((au.reg _ (by decide)).trans m)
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
  have last : Steps image v 11 11 (gather.res.toState v) := g
  refine ⟨_,_,(a.trans d).trans last,by omega,rfl,xv.trans xu,?_,hold.trans
    ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,?_⟩
  · change v.getReg .x4 + v.getReg .x24 = _
    rw [xv,xu,hold.reg _ (by decide)]

  · have mem : v.mem = s.mem := mv.trans mu
    have fixed (x : Word) : s.getMem x = v.getMem x := congrFun mem.symm x
    refine ⟨mem,rv.trans ru,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [fixed,source,← hold.reg .x19 (by decide)]
    all_goals first | rw [← lo]; rfl | rw [← hi']; rfl

theorem children (hp : s.pc = pc 119) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) {i : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i) :
    ∃ t k, Steps image s k k t ∧ k ≤ 17 ∧ t.pc = pc 136 ∧
      t.getReg .x4 = s.getReg .x4 ∧ t.getReg .x28 = s.getReg .x4 + s.getReg .x24 ∧ Hold s t := by
  obtain ⟨t,k,path,bound,last,base,serial,hold,_⟩ := children_exact hp m src hi ix
  exact ⟨t,k,path,bound,last,base,serial,hold⟩

theorem body (h : Hash) (hp : s.pc = pc 91) (p : Port s) (m : s.getReg .x23 = 2049#64)
    (src : Buffer (s.getReg .x19)) (slot : Room (s.getReg .x30))
    {i base n : Nat} (hi : i < 2049) (ix : s.getReg .x22 = w i)
    (start : (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = w base)
    (fit : base+256*n < 2^64)
    (choice : if s.getReg .x31 = 0 then s.getReg .x24 = w (256*n) else n = 35) :
    ∃ t, Charge h s t (1+n) (64+37*n) ∧ t.pc = pc 203 ∧ Hold s t := by
  have a := symRun_sound enter (here 91 3 (by decide)) s hp True.intro
  let u := enter.res.toState s
  have beginRun := Charge.steps (n := 3) h a (by rw [hp]; decide) (by rw [hp]; decide) (by decide)
  have au : Hold s u := ⟨SymState.regsPreserved rfl _ _, fun _ _ => rfl⟩
  have pu : u.pc = if (s.getReg .x31 == 0) then pc 119 else pc 94 := rfl
  have xu : u.getReg .x4 = w base := start
  have firstCall : ∃ v, Charge h s v 1 54 ∧ Hold s v ∧ v.pc = pc 193 ∧
      v.getReg .x4 = w base ∧ v.getReg .x28 = w (base+256*n) := by
    simp only [beq_iff_eq] at pu
    split at choice
    next z =>
      obtain ⟨v,k,d,lim,pv,xv,yv,av⟩ := children (pu.trans (if_pos z)) m src hi ix
      obtain ⟨t,b,bt⟩ := pair_call pv (av.port (au.port p)) h
      have load := Charge.steps h d (by rw [pu,if_pos z]; decide)
        (by rw [pu,if_pos z]; decide) (by omega)
      refine ⟨_,((beginRun.trans load).trans b).weaken (by omega),(au.trans av).trans bt.toHold,bt.next,
        bt.base.trans (xv.trans xu),?_⟩
      rw [bt.tag,yv,xu]
      change w base + s.getReg .x24 = _
      rw [choice,w_add]
    next z =>
      obtain ⟨v,b,bv⟩ := seed_call (pu.trans (if_neg z)) (au.port p) h
      refine ⟨_,(beginRun.trans b).weaken (by decide),au.trans bv.toHold,bv.next,bv.base.trans xu,?_⟩
      rw [bv.tag,xu,w_add,choice]
  obtain ⟨v,b,g,pv,xv,yv⟩ := firstCall
  have ok : Room (v.getReg .x30) := by rw [g.reg _ (by decide)]; exact slot
  obtain ⟨t,c,pt,f⟩ := chain h pv (g.port p) ok fit xv yv
  exact ⟨_,(b.trans c).weaken (by omega),pt,g.trans f⟩

#print axioms norm
#print axioms first
#print axioms second
#print axioms children_exact
#print axioms children
#print axioms body
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
