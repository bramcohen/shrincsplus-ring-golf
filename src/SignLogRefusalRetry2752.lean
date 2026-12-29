import SignLogRefusal2752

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
