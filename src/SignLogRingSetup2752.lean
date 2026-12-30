import SignLogRingLaunch2752

/-! Keep the instruction count in SignRingSetup2752. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge window)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

variable {d j : Nat}

private def proposed (s : MachineState) : Word :=
  1#64 <<< ((s.getMem (s.getReg .x10 + 280#64) + s.getReg .x9 + 1#64).toNat % 64)

theorem count_exact (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ k ≤ 7 ∧ t.pc = pc 70 ∧ Start d j t ∧
      t.getReg .x21 = w (width d j) ∧ t.mem = s.mem ∧ t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound power (here 63 6 (by decide)) s hp (by
    simp only [Result.obligs,power.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.port.input]
    decide)
  let u := power.res.toState s
  have ready : Start d j u := ⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
    r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst⟩
  have p : u.pc = if (proposed s).ult (s.getReg .x23) then pc 70 else pc 69 := rfl
  have len : u.getReg .x21 = proposed s := rfl
  have hd := r.hi
  have lt : 2^(d+j+1) < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have q : proposed s = w (2^(d+j+1)) := by
    have sum : (s.getMem (s.getReg .x10 + 280#64) + s.getReg .x9 + 1#64).toNat%64 = d+j+1 := by
      rw [r.port.input,show 4096 + 280#64 = 4376 from rfl,r.row,BitVec.toNat_add,BitVec.toNat_add,
        r.height,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      omega
    rw [proposed,sum]
    exact (w_shl 1 _).trans (by rw [one_mul])
  rw [q,r.limit,BitVec.ult,w,bv_ofNat_toNat_of_lt lt,show (2049 : Word).toNat = 2049 by rfl] at p
  simp only [decide_eq_true_eq] at p
  by_cases small : 2^(d+j+1) < 2049
  · rw [if_pos small] at p
    exact ⟨_,_,a,by decide,p,ready,by rw [len,q,width,min_eq_left small.le],rfl,rfl⟩
  · rw [if_neg small] at p
    have c := symRun_sound clamp (here 69 1 (by decide)) u p True.intro
    refine ⟨_,_,a.trans c,by decide,rfl,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
      r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst⟩,?_,rfl,rfl⟩
    rw [width,min_eq_right (le_of_not_gt small)]
    exact r.limit

theorem count (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ k ≤ 7 ∧ t.pc = pc 70 ∧ Start d j t ∧
      t.getReg .x21 = w (width d j) ∧ t.mem = s.mem := by
  obtain ⟨t,k,run,len,pt,rt,width,mem,_⟩ := count_exact hp r hj
  exact ⟨t,k,run,len,pt,rt,width,mem⟩

private theorem valid (hj : j ≤ 45) (a : Word) (b : Nat) (ha : a.toNat < 8)
    (hb : b = 1 ∨ b = 2 ∧ a.toNat%2 = 0) : accessValid (addr j + a) b = true := by
  apply accessValid_of_nat <;> rw [addr,w,BitVec.toNat_add,BitVec.toNat_ofNat]
  · unfold MEMORY_BYTES;omega
  · rcases hb with rfl|⟨rfl,_⟩ <;> omega

private theorem nonzero (x : BitVec 16) (y : BitVec 8) :
    ((x.zeroExtend 64 <<< (14:Nat)) + factor 45 + ((y.zeroExtend 64 + 13#64) <<< (8:Nat))) ≠ 0#64 := by
  have hx : x.zeroExtend 64 = w x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  have hy : y.zeroExtend 64 = w y.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  rw [hx,hy,show 13#64 = w 13 from rfl,factor,w_shl,w_add,w_add,w_shl,w_add]
  intro e
  have k := congrArg BitVec.toNat e
  rw [w,bv_ofNat_toNat_of_lt (by omega),show (0#64).toNat = 0 by rfl] at k
  omega

private theorem top_nonzero (r : Start d 45 s) (base : s.getReg .x27 = factor 45) :
    (top.res.toState s).getReg .x31 ≠ 0 := by
  simp only [Result.toState_getReg,top.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,
    LoadKind.fromWord,r.pointer,r.port.input,base]
  exact nonzero _ _

private theorem cap_eq (x : BitVec 8) :
    x.zeroExtend 64 <<< (8:Nat) = w (256*x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
  omega

def siblingTag (s : MachineState) (j : ℕ) : Word :=
  ((extractHalfword (s.getMem (addr j)) 1).zeroExtend 64 <<< (14:Nat)) + factor j +
    ((extractByte (s.getMem (addr j)) 6).zeroExtend 64 <<< (8:Nat))
def guardTag (s : MachineState) (j : ℕ) : Word :=
  ((extractHalfword (s.getMem (addr j)) 0).zeroExtend 64 <<< (14:Nat)) + factor j +
    ((((s.getByte 5166).zeroExtend 64) + 13#64) <<< (8:Nat))
theorem config_tag (r : Start d j s) :
    (config.res.toState s).getReg .x29 = siblingTag s j := by
  have base : (s.getReg .x9 <<< (26:Nat)) + w 256 = factor j := by rw [r.row,w_shl,w_add,factor]
  simp only [Result.toState_getReg,config.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,
    LoadKind.fromWord,r.pointer,siblingTag]
  rw [← base]
  simp only [BitVec.add_assoc]
  rfl
theorem top_tag (r : Start d 45 s) (base : s.getReg .x27 = factor 45) :
    (top.res.toState s).getReg .x31 = guardTag s 45 := by
  simp only [Result.toState_getReg,top.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,
    LoadKind.fromWord,r.pointer,r.port.input,base,guardTag]
  rfl

structure Tags (j : ℕ) (s t : MachineState) : Prop where
  radix : t.getReg .x3 = s.getReg .x3
  want : t.getReg .x29 = siblingTag s j
  guard : t.getReg .x31 = if j = 45 then guardTag s j else 0
  seed : j = 45 → t.getReg .x31 ≠ 0

private theorem configure (hp : s.pc = pc 70) (r : Start d j s) (hj : j ≤ 45)
    (len : s.getReg .x21 = w (width d j)) :
    ∃ t k, Steps image s k k t ∧ k ≤ 21 ∧ t.pc = pc 91 ∧ Site d j 0 (degree s j) t ∧ t.mem = s.mem ∧ Tags j s t := by
  have al : (addr j).toNat%8 = 0 := by rw [addr,w,BitVec.toNat_ofNat]; omega
  have a := symRun_sound config (here 70 14 (by decide)) s hp (by
    simp only [Result.obligs,config.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r.pointer,al,
      true_and]
    repeat' first | apply And.intro | exact valid hj _ _ (by decide) (by decide))
  let u := config.res.toState s
  have ready : Start d j u := ⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
    r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst⟩
  have p : u.pc = if !(s.getReg .x9 == 45#64) then pc 91 else pc 84 := rfl
  have z : u.getReg .x27 = factor j := by
    change (s.getReg .x9 <<< (26:Nat)) + w 256 = _
    rw [r.row,w_shl,w_add,factor]
  rw [r.row] at p
  by_cases last : j = 45
  · subst j
    have b := symRun_sound top (here 84 7 (by decide)) u (show u.pc = pc 84 from p) (by
      simp only [Result.obligs,top.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ready.pointer,ready.port.input]
      decide)
    refine ⟨_,_,a.trans b,by decide,rfl,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
      r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst,len,rfl,z,?_,?_⟩,rfl,?_⟩
    · rw [if_neg (top_nonzero ready z)]
      rfl
    · change 35 ≤ 255; decide
    · exact ⟨rfl,config_tag (s := s) r,(top_tag ready z).trans (if_pos rfl).symm,
        fun _ => top_nonzero ready z⟩
  · have ne : w j ≠ 45#64 := by
      intro e
      have k := congrArg BitVec.toNat e
      simp only [w,BitVec.toNat_ofNat] at k
      omega
    rw [if_pos (by simp [ne])] at p
    refine ⟨_,_,a,by decide,p,⟨ready.toFixed,r.dst,len,rfl,z,?_,?_⟩,rfl,?_⟩
    · rw [if_pos (show u.getReg .x31 = 0 from rfl),degree,if_neg last]
      simp only [Result.toState_getReg,config.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,
        LoadKind.fromWord,r.pointer]
      exact cap_eq _
    · rw [degree,if_neg last]
      omega
    · exact ⟨rfl,config_tag r,(if_neg last).symm,fun e => (last e).elim⟩

theorem setup_exact (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ k ≤ 28 ∧ t.pc = pc 91 ∧ Site d j 0 (degree s j) t ∧ t.mem = s.mem ∧ Tags j s t := by
  obtain ⟨u,i,a,li,pu,ru,len,mem,rad⟩ := count_exact hp r hj
  obtain ⟨t,k,b,lk,pt,rt,out,tags⟩ := configure pu ru hj len
  have f : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  rw [f.degree_eq hj] at rt
  refine ⟨_,_,a.trans b,by omega,pt,rt,out.trans mem, tags.radix.trans rad,?_,?_,tags.seed⟩
  · simp only [tags.want,siblingTag,MachineState.getMem,mem]
  · simp only [tags.guard,guardTag,MachineState.getByte,MachineState.getMem,mem]

theorem setup (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ k ≤ 28 ∧ t.pc = pc 91 ∧ Site d j 0 (degree s j) t ∧ t.mem = s.mem := by
  obtain ⟨t,k,run,len,pt,rt,mem,_⟩ := setup_exact hp r hj
  exact ⟨t,k,run,len,pt,rt,mem⟩

#print axioms count_exact
#print axioms config_tag
#print axioms top_tag
#print axioms setup_exact
#print axioms count
#print axioms valid
#print axioms nonzero
#print axioms top_nonzero
#print axioms cap_eq
#print axioms configure
#print axioms setup
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
