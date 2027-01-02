import SignRingSetup2752

/-! Run ordinary rows 45 through 2, stopping at the first short-row
instruction. The block count uses the concrete packed cap bytes at
entry, whose addresses are outside both output buffers. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState}

variable {d j n : Nat}

abbrev swap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x21) (.c 5#64))
  let e1 : E := (.bin .sub (.reg .x20) e0)
  let e2 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e1, r8 := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64)), r9 := e2, r19 := e1, r20 := (.reg .x19), r25 := (.c 2#64), r30 := (.bin .add (.reg .x30) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.ite .geu e2 (.c 2#64) (.c 0x6a8c#64) (.c 0x6cf8#64)), .branch, 9, 9⟩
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

#print axioms row
#print axioms run
#print axioms piece
end Alias29.U2752.Signer.Scan.RingRows
