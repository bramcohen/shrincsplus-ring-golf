import SymIrAbbrev2752
import SignRingColumns2752

/-! Row width and metadata setup. The initial row has a nonzero
guard tag and starts from seeds. Later rows use their stored cap. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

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

#print axioms setup
end Alias29.U2752.Signer.Scan.RingRows
