import SymIrAbbrev2752
import SignRingColumns2752

namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

section
variable {s t : MachineState}

variable {d j : Nat}

abbrev power.res : Result :=
  let e0 := (bA (eR .x10) (eC 0x118))
  let e1 := (.ld e0)
  let e2 := (bA e1 (eR .x9))
  let e3 := (bA e2 (eC 1))
  let e4 := (bL (eC 1) e3)
  ⟨⟨{ RegFile.init with r21 := e4, r22 := (eC 1) }, [], [.valid (mA .x10 0x118) 8]⟩, (.ite .ltu e4 (eR .x23) (eC 0x6aa8) (eC 0x6aa4)), .branch, 6, 6⟩
theorem power : (symRun {} (part 63 6) (pc 63) 6) = some power.res := by rfl
abbrev clamp.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (eR .x23) }, [], []⟩, (eC 0x6aa8), .fuel, 1, 1⟩
theorem clamp : (symRun {} (part 69 1) (pc 69) 1) = some clamp.res := by rfl
abbrev config.res : Result :=
  let e0 := (.ld (eR .x8))
  let e1 := (.un (.ld .hu 2) e0)
  let e2 := (bL (eR .x9) (eC 26))
  ⟨⟨{ RegFile.init with r6 := (eC 45), r22 := (eC 0), r24 := (bL (.un (.ld .bu 5) e0) (eC 8)), r25 := e1, r27 := (bA e2 (eC 0x100)), r29 := (bA (bA (bA (bL e1 (eC 14)) e2) (eC 0x100)) (bL (.un (.ld .bu 6) e0) (eC 8))), r31 := (eC 0) }, [], [.valid (mA .x8 6) 1, .valid (mA .x8 2) 2, .align8 (eR .x8), .valid (mA .x8 5) 1]⟩, (.ite .ne (eR .x9) (eC 45) (eC 0x6afc) (eC 0x6ae0)), .branch, 14, 14⟩
theorem config : (symRun {} (part 70 14) (pc 70) 14) = some config.res := by rfl
abbrev top.res : Result :=
  let e0 := (bA (eR .x10) (eC 0x428))
  let e1 := (.ld e0)
  let e2 := (.un (.ld .bu 6) e1)
  let e3 := (bA e2 (eC 13))
  let e4 := (bL e3 (eC 8))
  let e5 := (.ld (eR .x8))
  let e6 := (.un (.ld .hu 0) e5)
  ⟨⟨{ RegFile.init with r6 := e4, r26 := e6, r31 := (bA (bA (bL e6 (eC 14)) (eR .x27)) e4) }, [], [.align8 (eR .x10), .valid (mA .x10 0x42e) 1, .align8 (eR .x8), .valid (mA .x8 0) 2]⟩, (eC 0x6afc), .fuel, 7, 7⟩
theorem top : (symRun {} (part 84 7) (pc 84) 7) = some top.res := by rfl

private def proposed (s : MachineState) : Word :=
  1#64 <<< ((s.getMem (s.getReg .x10 + 280#64) + s.getReg .x9 + 1#64).toNat % 64)

theorem count (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 70 ∧ Start d j t ∧
      t.getReg .x21 = w (width d j) ∧ t.mem = s.mem := by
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
    exact ⟨_,_,a,p,ready,by rw [len,q,width,min_eq_left small.le],rfl⟩
  · rw [if_neg small] at p
    have c := symRun_sound clamp (here 69 1 (by decide)) u p True.intro
    refine ⟨_,_,a.trans c,rfl,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
      r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst⟩,?_,rfl⟩
    rw [width,min_eq_right (le_of_not_gt small)]
    exact r.limit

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

private theorem configure (hp : s.pc = pc 70) (r : Start d j s) (hj : j ≤ 45)
    (len : s.getReg .x21 = w (width d j)) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 91 ∧ Site d j 0 (degree s j) t ∧ t.mem = s.mem := by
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
    refine ⟨_,_,a.trans b,rfl,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,
      r.pointer,r.row,r.src,r.limit,r.path,r.height,r.lo,r.hi⟩,r.dst,len,rfl,z,?_,?_⟩,rfl⟩
    · rw [if_neg (top_nonzero ready z)]
      rfl
    · change 35 ≤ 255; decide
  · have ne : w j ≠ 45#64 := by
      intro e
      have k := congrArg BitVec.toNat e
      simp only [w,BitVec.toNat_ofNat] at k
      omega
    rw [if_pos (by simp [ne])] at p
    refine ⟨_,_,a,p,⟨ready.toFixed,r.dst,len,rfl,z,?_,?_⟩,rfl⟩
    · rw [if_pos (show u.getReg .x31 = 0 from rfl),degree,if_neg last]
      simp only [Result.toState_getReg,config.res,RegFile.get,E.eval,UnOp.eval,BinOp.eval,
        LoadKind.fromWord,r.pointer]
      exact cap_eq _
    · rw [degree,if_neg last]
      omega

theorem setup (hp : s.pc = pc 63) (r : Start d j s) (hj : j ≤ 45) :
    ∃ t k, Steps image s k k t ∧ t.pc = pc 91 ∧ Site d j 0 (degree s j) t ∧ t.mem = s.mem := by
  obtain ⟨u,_,a,pu,ru,len,mem⟩ := count hp r hj
  obtain ⟨t,_,b,pt,rt,out⟩ := configure pu ru hj len
  have f : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  rw [f.degree_eq hj] at rt
  exact ⟨_,_,a.trans b,pt,rt,out.trans mem⟩
end

variable {s t : MachineState}

variable {d j n : Nat}

abbrev swap.res : Result :=
  let e0 := (bL (eR .x21) (eC 5))
  let e1 := (bS (eR .x20) e0)
  let e2 := (bA (eR .x9) (eC 0xffffffffffffffff))
  ⟨⟨{ RegFile.init with r6 := e1, r8 := (bA (eR .x8) (eC 0xfffffffffffffff8)), r9 := e2, r19 := e1, r20 := (eR .x19), r25 := (eC 2), r30 := (bA (eR .x30) (eC 0xffffffffffffffe0)) }, [], []⟩, (.ite .geu e2 (eC 2) (eC 0x6a8c) (eC 0x6cf8)), .branch, 9, 9⟩
theorem swap : (symRun {} (part 209 9) (pc 209) 9) = some swap.res := by rfl

theorem finish (hp : s.pc = pc 209) (hj : j < 45)
    (r : Site d (j+1) (width d (j+1)) n s) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = (if 2 ≤ j then pc 63 else pc 218) ∧
      Start d j t ∧ t.mem = s.mem := by
  have a := symRun_sound swap (here 209 9 (by decide)) s hp True.intro
  have sub : s.getReg .x9 + 18446744073709551615#64 = w j := by
    rw [r.row]
    exact bv_add_neg_one (by omega)
  refine ⟨_,a,?_,⟨⟨r.state,⟨r.port.mode,r.port.input,r.port.len,r.port.output⟩,?_,sub,?_,
    r.limit,?_,r.height,r.lo,r.hi⟩,?_⟩,rfl⟩
  · simp only [Result.toState_pc,swap.res,E.eval,BinOp.eval,CmpOp.eval,sub]
    rw [BitVec.ult,w,bv_ofNat_toNat_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat,Bool.not_eq_true',decide_eq_false_iff_not]
    split <;> split <;> first | rfl | omega
  · change s.getReg .x8 + 18446744073709551608#64 = addr j
    rw [r.pointer,addr,show 5184+8*(j+1) = 5184+8*j+8 by omega,← w_add,BitVec.add_assoc,
      show w 8 + 18446744073709551608#64 = 0#64 from rfl,BitVec.add_zero,addr]
  · change s.getReg .x20 - (s.getReg .x21 <<< (5:Nat)) = _
    rw [r.dst,r.count,w_shl,show width d (j+1)*2^5 = 32*width d (j+1) by omega,← w_add]
    exact add_sub_cancel_right _ _
  · change s.getReg .x30 + 18446744073709551584#64 = slot j
    rw [r.path,slot,show 8224+32*(j+1) = 8224+32*j+32 by omega,← w_add,BitVec.add_assoc,
      show w 32 + 18446744073709551584#64 = 0#64 from rfl,BitVec.add_zero,slot]
  · change s.getReg .x19 = w (buffer j)
    rw [r.src,buffer,buffer,show (j+1+1)%2 = j%2 by omega]

theorem row (h : Hash) (hp : s.pc = pc 63) (hj : j < 45) (r : Start d (j+1) s) :
    ∃ t, Run h s t (width d (j+1) * (1+degree s (j+1))) ∧
      t.pc = (if 2 ≤ j then pc 63 else pc 218) ∧ Start d j t ∧ Frame s t := by
  obtain ⟨u,_,a,pu,ru,mem⟩ := setup hp r (by omega)
  obtain ⟨v,b,pv,rv,f⟩ := columns h (by omega) ru
    (pu.trans (if_pos (width_pos _ _)).symm) (width d (j+1)) (Nat.zero_add _)
  obtain ⟨t,c,pt,rt,out⟩ := finish pv hj rv
  have g : Frame s u := fun _ _ => by rw [MachineState.getMem,mem]; rfl
  have q : Frame v t := fun _ _ => by rw [MachineState.getMem,out]; rfl
  refine ⟨_,?_,pt,rt,(g.trans f).trans q⟩
  simpa only [Nat.zero_add,Nat.add_zero] using ((Run.steps a).trans b).trans (.steps c)

def blocks (s : MachineState) (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => width d (k+2)*(1+degree s (k+2)) + blocks s d k

theorem Frame.blocks_eq (f : Frame s t) (k : Nat) (hk : k ≤ 44) :
    blocks t d k = blocks s d k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks,blocks,f.degree_eq (by omega),ih (by omega)]

theorem descend (h : Hash) (k : Nat) (hk : k ≤ 44) (r : Start d (k+1) s)
    (hp : s.pc = if 2 ≤ k+1 then pc 63 else pc 218) :
    ∃ t, Run h s t (blocks s d k) ∧ t.pc = pc 218 ∧ Start d 1 t ∧ Frame s t := by
  induction k generalizing s with
  | zero =>
    rw [if_neg (by decide)] at hp
    exact ⟨_,.steps (Steps.refl _),hp,r,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,a,pu,ru,f⟩ := row h (hp.trans (if_pos (by omega))) (by omega) r
    obtain ⟨t,b,pt,rt,g⟩ := ih (by omega) ru pu
    rw [f.blocks_eq k (by omega)] at b
    exact ⟨_,a.trans b,pt,rt,f.trans g⟩

theorem run (h : Hash) (hp : s.pc = 0x6a8c) (r : Start d 45 s) :
    ∃ t, Run h s t (blocks s d 44) ∧ t.pc = 0x6cf8 ∧ Start d 1 t ∧ Frame s t :=
  descend h 44 (by decide) r hp

/-- Projection of the three bounds used to start the short rows. -/
theorem Start.short (r : Start d 1 s) :
    0x80000 ≤ (s.getReg .x19).toNat ∧ (s.getReg .x19).toNat % 8 = 0 ∧
    (s.getReg .x19).toNat + 32*(8*2^d) ≤ 2^24 := by
  rw [r.src,show (w (buffer (1+1))).toNat = 0xb8020 by rfl]
  have lo := r.lo
  have hi := r.hi
  obtain rfl | rfl | rfl : d = 4 ∨ d = 5 ∨ d = 6 := by omega
  all_goals decide

theorem piece (h : Hash) (hp : s.pc = 0x6a8c) (r : Start d 45 s) :
    PaidSign.Piece image h (fun t => t.pc = 0x6cf8 ∧ Start d 1 t ∧ Frame s t) s
      (blocks s d 44) := by
  obtain ⟨t,a,out⟩ := run h hp r
  exact a.piece out

end Alias29.U2752.Signer.Scan.RingRows
