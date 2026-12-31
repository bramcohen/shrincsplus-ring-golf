import SignLogSites2752
-- measurement only, never merge: StrataKtcT5 cee444f0a
set_option debug.skipKernelTC true
section

/-! The six local refusal exits of the redesigned signer. Start after the
callback restores x3, with status four in x10. The tree turns that result
into zero before returning to the caller's two tests. -/
namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

inductive Row where
  | ht0 | ht1 | ht2 | owner4 | owner5 | owner6

def Row.stop : Row → Word
  | .ht0 => 0x3da8
  | .ht1 => 0x48bc
  | .ht2 => 0x53c0
  | .owner4 => 0x7bc8
  | .owner5 => 0x83ac
  | .owner6 => 0x8c10

def Row.control : Row → Word
  | .ht0 | .ht1 | .ht2 => 0xb2000
  | .owner4 | .owner5 | .owner6 => 0x100000

def Row.caller : Row → Word
  | .ht0 => 0x1f74
  | .ht1 => 0x1e10
  | .ht2 => 0x1c88
  | .owner4 => 0x7190
  | .owner5 => 0x7248
  | .owner6 => 0x7300

def Row.failure : Row → Word
  | .ht0 => 0x8cd8
  | .ht1 => 0x143c
  | .ht2 => 0x142c
  | .owner4 | .owner5 | .owner6 => 0x8ce8

private theorem test_at (r : Row) : CodeAt image r.stop [0xffc50493,0x04048863] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem miss_at (r : Row) :
    CodeAt image (r.stop + 84) [0x00000513,0x0001b083,0x00008067] := by
  cases r <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem caller_at (r : Row) :
    CodeAt image r.caller [0x00400313,0x00651463] ∧
      CodeAt image (r.caller + 12) [0x00051463] := by
  cases r <;> constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState}

/-- The taken branch skips twenty words from the branch PC to the local miss. -/
theorem Row.to_miss (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4) :
    Steps image s 2 2 ((s.setReg .x9 0).setPC (r.stop + 84)) := by
  let u := (s.setReg .x9 0).setPC (r.stop + 4)
  have code := test_at r
  have sub : fetch image s = some (.base (.ADDI .x9 .x10 (-4))) :=
    (CodeAt.fetch code s pc).trans rfl
  have first : ordinaryStep s (.base (.ADDI .x9 .x10 (-4))) = some u := by
    change some ((s.setReg .x9 (s.getReg .x10 + (-4#64))).setPC (s.pc+4)) = _
    rw [pc,four]
    rfl
  have test : fetch image u = some (.base (.BEQ .x9 .x0 80)) :=
    (CodeAt.fetch_at code 1 _ rfl u rfl).trans rfl
  have taken : ordinaryStep u (.base (.BEQ .x9 .x0 80)) =
      some ((s.setReg .x9 0).setPC (r.stop + 84)) := by
    change some (u.setPC (r.stop + 4 + 80)) = _
    rw [BitVec.add_assoc]
    rfl
  exact .step sub first (.step test taken (.refl _))

def returned (r : Row) (s : MachineState) : MachineState :=
  (((s.setReg .x9 0).setReg .x10 0).setReg .x1 r.caller).setPC r.caller

/-- The miss zeros x10, reloads x1 from the control block and returns.
The incoming x1 and all other memory words are unrestricted. -/
theorem Row.returns (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    Steps image s 5 5 (returned r s) := by
  let u := (s.setReg .x9 0).setPC (r.stop + 84)
  let v := (u.setReg .x10 0).setPC (r.stop + 84 + 4)
  let z := (v.setReg .x1 r.caller).setPC (r.stop + 84 + 8)
  have code := miss_at r
  have li : fetch image u = some (.base (.ADDI .x10 .x0 0)) :=
    (CodeAt.fetch code u rfl).trans rfl
  have zero : ordinaryStep u (.base (.ADDI .x10 .x0 0)) = some v := rfl
  have ld : fetch image v = some (.base (.LD .x1 .x3 0)) :=
    (CodeAt.fetch_at code 1 _ rfl v rfl).trans rfl
  have load : ordinaryStep v (.base (.LD .x1 .x3 0)) = some z := by
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl, Micro.exec, BitVec.add_zero,
      show v.getReg .x3 = r.control from base, LoadKind.width,
      if_pos (show accessValid r.control 8 = true by cases r <;> decide), LoadKind.read,
      show v.getMem r.control = r.caller from link, show v.pc = r.stop+84+4 from rfl,
      BitVec.add_assoc]
    rfl
  have ret := Steps.of_ret code 2 rfl z rfl
  rw [show z.getReg .x1 = r.caller from rfl,
    show r.caller &&& ~~~1#64 = r.caller by cases r <;> rfl] at ret
  exact (r.to_miss pc four).trans (.step li zero (.step ld load ret))

theorem returned_frame (r : Row) (s : MachineState) :
    (returned r s).pc = r.caller ∧ (returned r s).getReg .x10 = 0 ∧
      (returned r s).getReg .x1 = r.caller ∧
      RegsPreserved [.x1,.x9,.x10] s (returned r s) ∧ (returned r s).mem = s.mem := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro reg hreg
  cases reg <;> first | rfl | exact absurd hreg (by decide)

private theorem jump (r : Row) (s : MachineState) (pc : s.pc = r.caller + 16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = r.failure ∧ (∀ i, t.getReg i = s.getReg i) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) := by
  cases r with
  | ht0 => exact Log.to_branch s pc
  | ht1 | ht2 =>
    exact Log.site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl
      ⟨rfl,rfl⟩ (fun i => by cases i <;> rfl) rfl rfl s pc
  | owner4 => exact Log.to_owner₁ s pc
  | owner5 => exact Log.to_owner₂ s pc
  | owner6 => exact Log.to_owner₃ s pc

structure Missed (r : Row) (s t : MachineState) : Prop where
  pc : t.pc = r.failure
  zero : t.getReg .x10 = 0
  link : t.getReg .x1 = r.caller
  regs : RegsPreserved [.x1,.x6,.x9,.x10] s t
  mem : t.mem = s.mem

/-- x10 is already zero when the caller compares it first with four,
then with zero. The first test skips reject and the second reaches the
row's failure jump. -/
theorem Row.dispatch (r : Row) (s : MachineState) :
    ∃ t, Steps image (returned r s) 4 4 t ∧ Missed r s t := by
  let u := ((returned r s).setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 12)
  let y := v.setPC (r.caller + 16)
  obtain ⟨first,last⟩ := caller_at r
  have li : fetch image (returned r s) = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ rfl).trans rfl
  have four : ordinaryStep (returned r s) (.base (.ADDI .x6 .x0 4)) = some u := rfl
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    change some (u.setPC (r.caller + 4 + 8)) = _
    rw [BitVec.add_assoc]
    rfl
  have check0 : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch last v rfl).trans rfl
  have take : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    change some (v.setPC (r.caller + 12 + 4)) = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨t,step,pc,regs,mem,_⟩ := jump r y rfl
  refine ⟨t,.step li four (.step check4 skip (.step check0 take step)),
    pc,regs .x10,regs .x1,?_,mem⟩
  intro i hi
  rw [regs]
  cases i <;> first | rfl | exact absurd hi (by decide)

/-- All six callbacks, from the status-four cut through the local failure tests. -/
theorem Row.refused (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller) :
    ∃ t, Steps image s 9 9 t ∧ Missed r s t := by
  obtain ⟨t,tail,out⟩ := r.dispatch s
  exact ⟨t,(r.returns pc four base link).trans tail,out⟩

#print axioms Row.to_miss
#print axioms Row.returns
#print axioms returned_frame
#print axioms Row.dispatch
#print axioms Row.refused
end Alias29.U2752.SignerLog.Refusal
end
section

/-! Follow each refusal handler through the log append or bitmap store to retry. -/
namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000

private theorem bitmap_at : CodeAt image 0x142c
    [0x04013303,0x00100393,0x00730023,0x0180006f,
     0x04813303,0x05013383,0x00034403,0x0083e3b3,0x00730023] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem offset_zero (x : Word) : x + signExtend12 0 = x := BitVec.add_zero x

private theorem ld (s : MachineState) (r : Reg) (off : BitVec 12)
    (stack : s.getReg .x2 = 0x18d0)
    (valid : accessValid (0x18d0 + signExtend12 off) 8 = true) :
    ordinaryStep s (.base (.LD r .x2 off)) =
      some ((s.setReg r (s.getMem (0x18d0 + signExtend12 off))).setPC (s.pc + 4)) := by
  rw [classify_sound (m := .load .d r .x2 (signExtend12 off)) rfl, Micro.exec,
    stack, LoadKind.width, if_pos valid]
  rfl

def merged (s : MachineState) : BitVec 8 :=
  (s.getMem 0x1920 ||| (s.getByte (s.getMem 0x1918)).zeroExtend 64).truncate 8

structure Written (s t : MachineState) (a : Word) (b : BitVec 8) : Prop where
  pc : t.pc = 0x1450
  regs : RegsPreserved [.x6,.x7,.x8] s t
  mem : t.mem = (s.setByte a b).mem

theorem Written.old {s t : MachineState} {a : Word} {b : BitVec 8}
    (w : Written s t a b) (q : Word) (ne : q ≠ alignToDword a) : t.getMem q = s.getMem q :=
  (congrFun w.mem q).trans (MachineState.getMem_setMem_ne ne)

/-- The count word and every slot, occupied or empty, survive a bitmap write. -/
def LogFrame (s t : MachineState) : Prop :=
  ∀ i : Nat, i ≤ 26 → t.getMem (BitVec.ofNat 64 (0x58200 + 8*i)) =
    s.getMem (BitVec.ofNat 64 (0x58200 + 8*i))

private theorem Written.keeps {s t : MachineState} {a : Word} {b : BitVec 8}
    (w : Written s t a b)
    (whereAt : (0x58000 ≤ a.toNat ∧ a.toNat < 0x58200) ∨ 0x59000 ≤ a.toNat) :
    LogFrame s t := by
  intro i hi
  apply w.old
  intro h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), alignToDword_toNat] at eq
  omega

variable {s : MachineState}

/-- Store one at the saved third-coordinate address and jump over the pair code. -/
theorem write_third (pc : s.pc = 0x142c) (stack : s.getReg .x2 = 0x18d0)
    (valid : accessValid (s.getMem 0x1910) 1 = true) :
    ∃ t, Steps image s 4 4 t ∧ Written s t (s.getMem 0x1910) 1 := by
  let u := (s.setReg .x6 (s.getMem 0x1910)).setPC 0x1430
  let v := (u.setReg .x7 1).setPC 0x1434
  let w := (v.setByte (s.getMem 0x1910) 1).setPC 0x1438
  have load : ordinaryStep s (.base (.LD .x6 .x2 64)) = some u := by
    rw [ld _ _ _ stack (by decide), pc]
    rfl
  have op₀ : fetch image s = some (.base (.LD .x6 .x2 64)) :=
    (CodeAt.fetch bitmap_at s pc).trans rfl
  have op₁ : fetch image u = some (.base (.ADDI .x7 .x0 1)) :=
    (CodeAt.fetch_at bitmap_at 1 _ rfl u rfl).trans rfl
  have op₂ : fetch image v = some (.base (.SB .x6 .x7 0)) :=
    (CodeAt.fetch_at bitmap_at 2 _ rfl v rfl).trans rfl
  have op₃ : fetch image w = some (.base (.JAL .x0 24)) :=
    (CodeAt.fetch_at bitmap_at 3 _ rfl w rfl).trans rfl
  have store : Steps image v 1 1 w := by
    have h := Steps.of_sb op₂ (by rw [offset_zero]; exact valid)
    rw [offset_zero] at h
    exact h
  refine ⟨w.setPC 0x1450, .step op₀ load (.step op₁ (show _ = some v from rfl)
    (store.trans (.step op₃ rfl (.refl _)))), rfl, ?_, rfl⟩
  intro i hi
  cases i <;> first | rfl | exact absurd hi (by decide)

/-- OR the saved mask into the saved pair byte. -/
theorem write_pair (pc : s.pc = 0x143c) (stack : s.getReg .x2 = 0x18d0)
    (valid : accessValid (s.getMem 0x1918) 1 = true) :
    ∃ t, Steps image s 5 5 t ∧ Written s t (s.getMem 0x1918) (merged s) := by
  let u := (s.setReg .x6 (s.getMem 0x1918)).setPC 0x1440
  let v := (u.setReg .x7 (s.getMem 0x1920)).setPC 0x1444
  let w := (v.setReg .x8 ((s.getByte (s.getMem 0x1918)).zeroExtend 64)).setPC 0x1448
  let z := execInstrBr w (.OR .x7 .x7 .x8)
  have addrLoad : ordinaryStep s (.base (.LD .x6 .x2 72)) = some u := by
    rw [ld _ _ _ stack (by decide), pc]
    rfl
  have maskLoad : ordinaryStep u (.base (.LD .x7 .x2 80)) = some v := by
    rw [ld _ _ _ (show u.getReg .x2 = 0x18d0 from stack) (by decide)]
    rfl
  have op₀ : fetch image s = some (.base (.LD .x6 .x2 72)) :=
    (CodeAt.fetch_at bitmap_at 4 _ rfl s pc).trans rfl
  have op₁ : fetch image u = some (.base (.LD .x7 .x2 80)) :=
    (CodeAt.fetch_at bitmap_at 5 _ rfl u rfl).trans rfl
  have op₂ : fetch image v = some (.base (.LBU .x8 .x6 0)) :=
    (CodeAt.fetch_at bitmap_at 6 _ rfl v rfl).trans rfl
  have op₃ : fetch image w = some (.base (.OR .x7 .x7 .x8)) :=
    (CodeAt.fetch_at bitmap_at 7 _ rfl w rfl).trans rfl
  have op₄ : fetch image z = some (.base (.SB .x6 .x7 0)) :=
    (CodeAt.fetch_at bitmap_at 8 _ rfl z rfl).trans rfl
  have load : Steps image v 1 1 w := by
    have h := Steps.of_lbu op₂ (by rw [offset_zero]; exact valid)
    rw [offset_zero] at h
    exact h
  have store := Steps.of_sb op₄ (by rw [offset_zero]; exact valid)
  rw [offset_zero] at store
  refine ⟨_, .step op₀ addrLoad (.step op₁ maskLoad (load.trans (.step op₃ (show _ = some z from rfl)
    store))), rfl, ?_, rfl⟩
  intro i hi
  cases i <;> first | rfl | exact absurd hi (by decide)

/-- The count must have room for another entry only on append paths. -/
def Row.Ready (r : Row) (s : MachineState) : Prop :=
  match r with
  | .ht1 => 0x59000 ≤ (s.getMem 0x1918).toNat ∧ (s.getMem 0x1918).toNat < 0x59000 + 412 * 64
  | .ht2 => 0x58000 ≤ (s.getMem 0x1910).toNat ∧ (s.getMem 0x1910).toNat < 0x58000 + 412
  | _ => Log.count s < 26

def Row.extra : Row → Nat
  | .ht0 => 13
  | .ht1 => 5
  | .ht2 => 4
  | _ => 12

theorem Row.extra_le (r : Row) : r.extra ≤ 13 := by cases r <;> decide

def Row.Effect (r : Row) (s t : MachineState) : Prop :=
  match r with
  | .ht0 => Log.Appended s t ((s.getMem 4320 >>> 9) <<< 1)
  | .ht1 => Written s t (s.getMem 0x1918) (merged s) ∧ LogFrame s t
  | .ht2 => Written s t (s.getMem 0x1910) 1 ∧ LogFrame s t
  | _ => Log.Appended s t (s.getMem 4320 <<< 1 ||| 1#64)

/-- The two bitmap regions and the 27 log words from §3 of FSOwnerImage2752. -/
def Region (q : Word) : Prop :=
  (0x58000 ≤ q.toNat ∧ q.toNat < 0x58000 + 412) ∨
  (0x59000 ≤ q.toNat ∧ q.toNat < 0x59000 + 412 * 64) ∨
  ∃ i : Nat, i ≤ 26 ∧ q = BitVec.ofNat 64 (0x58200 + 8*i)

theorem packed_outside : ¬ Region 4320 := by
  rintro (h | h | ⟨i,hi,h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · have eq := congrArg BitVec.toNat h
    rw [show (4320 : Word).toNat = 4320 by rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    omega

private theorem append_frame {t : MachineState} {key : Word}
    (app : Log.Appended s t key) (small : Log.count s < 26) (q : Word) (out : ¬ Region q) :
    t.getMem q = s.getMem q := by
  apply app.old
  · intro h
    exact out (.inr (.inr ⟨0,by decide,h⟩))
  · intro h
    apply out
    refine .inr (.inr ⟨Log.count s + 1,by omega,?_⟩)
    rw [h, show 0x58208 + 8 * Log.count s = 0x58200 + 8 * (Log.count s + 1) by omega]

theorem Row.frame (r : Row) {t : MachineState} (ready : r.Ready s)
    (effect : r.Effect s t) (q : Word) (out : ¬ Region q) : t.getMem q = s.getMem q := by
  cases r with
  | ht1 =>
    simp only [Row.Effect] at effect
    simp only [Row.Ready] at ready
    apply effect.1.old
    rintro rfl
    apply out
    right; left
    rw [alignToDword_toNat]
    omega
  | ht2 =>
    simp only [Row.Effect] at effect
    simp only [Row.Ready] at ready
    apply effect.1.old
    rintro rfl
    apply out
    left
    rw [alignToDword_toNat]
    omega
  | ht0 | owner4 | owner5 | owner6 =>
    simp only [Row.Effect] at effect
    exact append_frame effect ready q out

/-- From a failure handler to retry, including its exact write. -/
theorem Row.handle (r : Row) (pc : s.pc = r.failure) (stack : s.getReg .x2 = 0x18d0)
    (ready : r.Ready s) :
    ∃ t, Steps image s r.extra r.extra t ∧ t.pc = 0x1450 ∧ t.getReg .x2 = 0x18d0 ∧
      t.getReg .x10 = s.getReg .x10 ∧ r.Effect s t := by
  cases r with
  | ht1 =>
    simp only [Row.Ready] at ready
    obtain ⟨t,steps,w⟩ := write_pair pc stack
      (accessValid_of_nat _ 1 (by unfold MEMORY_BYTES; omega) (Nat.mod_one _))
    exact ⟨t,steps,w.pc,(w.regs .x2 (by decide)).trans stack,w.regs .x10 (by decide),w,w.keeps (by omega)⟩
  | ht2 =>
    simp only [Row.Ready] at ready
    obtain ⟨t,steps,w⟩ := write_third pc stack
      (accessValid_of_nat _ 1 (by unfold MEMORY_BYTES; omega) (Nat.mod_one _))
    exact ⟨t,steps,w.pc,(w.regs .x2 (by decide)).trans stack,w.regs .x10 (by decide),w,w.keeps (by omega)⟩
  | ht0 =>
    have small : Log.count s < 26 := ready
    obtain ⟨t,steps,app⟩ := Log.branch s pc (by omega) (by rw [stack]; decide)
    rw [stack] at app
    exact ⟨t,steps,app.pc,(app.regs .x2 (by decide)).trans stack,app.regs .x10 (by decide),app⟩
  | owner4 | owner5 | owner6 =>
    have small : Log.count s < 26 := ready
    obtain ⟨t,steps,app⟩ := Log.owner s pc (by omega) (by rw [stack]; decide)
    rw [stack] at app
    exact ⟨t,steps,app.pc,(app.regs .x2 (by decide)).trans stack,app.regs .x10 (by decide),app⟩

/-- All six status-four exits reach retry with x10 zero and the packed point unchanged. -/
theorem Row.retry (r : Row) (pc : s.pc = r.stop) (four : s.getReg .x10 = 4)
    (base : s.getReg .x3 = r.control) (link : s.getMem r.control = r.caller)
    (stack : s.getReg .x2 = 0x18d0) (ready : r.Ready s) :
    ∃ t u, Steps image s 9 9 t ∧ Missed r s t ∧ Steps image t r.extra r.extra u ∧
      Steps image s (9 + r.extra) (9 + r.extra) u ∧ u.pc = 0x1450 ∧
      u.getReg .x2 = 0x18d0 ∧ u.getReg .x10 = 0 ∧ u.getMem 4320 = s.getMem 4320 ∧
      r.Effect t u ∧ ∀ q, ¬ Region q → u.getMem q = s.getMem q := by
  obtain ⟨t,front,miss⟩ := r.refused pc four base link
  have mem (q : Word) : t.getMem q = s.getMem q := congrFun miss.mem q
  have pre : r.Ready t := by
    cases r <;> simp only [Row.Ready, Log.count, mem] <;> exact ready
  obtain ⟨u,tail,done,sp,status,effect⟩ :=
    r.handle miss.pc ((miss.regs .x2 (by decide)).trans stack) pre
  have keep (q : Word) (out : ¬ Region q) : u.getMem q = s.getMem q :=
    (r.frame pre effect q out).trans (mem q)
  exact ⟨t,u,front,miss,tail,front.trans tail,done,sp,status.trans miss.zero,keep _ packed_outside,
    effect,keep⟩

#print axioms Written.old
#print axioms write_third
#print axioms write_pair
#print axioms Row.extra_le
#print axioms packed_outside
#print axioms Row.frame
#print axioms Row.handle
#print axioms Row.retry
end Alias29.U2752.SignerLog.Refusal
end
