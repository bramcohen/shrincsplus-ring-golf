import Alias29PkPack
/- Adapted from 2756 Match/Machine/PkMath, PkWords, PkCalls and S2795/Machine helpers. -/
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
open Dp ShrincsGolfCandidate.S2795.Scheme
set_option maxHeartbeats 350000
abbrev ADDR_HBUF := 4096#64
variable {im : Image} {base : Word}
theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => by cases r <;> rfl

theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
    (h : ∀ i < ws.length, a ≠ base + BitVec.ofNat 64 (8 * i)) :
    (s.writeWords base ws).getMem a = s.getMem a := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    simp only [MachineState.writeWords]
    rw [ih]
    · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
    · intro i hi
      have hne := h (i + 1) (by simp; omega)
      intro heq; apply hne
      rw [heq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
    (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash; rw [MachineState.getMem_setPC]
  apply getMem_writeWords_ne; intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2
  · exact h3

theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).getMem (s.getReg .x12) = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 8#64) = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 16#64) = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 24#64) = ans.extractLsb' 192 64 := by
  unfold writeHash
  simp only [MachineState.getMem_setPC, MachineState.writeWords]
  generalize s.getReg .x12 = d
  have hne8  : d ≠ d + 8#64  := by intro h; have := congrArg (· - d) h; simp at this
  have hne16 : d ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne24 : d ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_16 : d + 8#64 ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_24 : d + 8#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne16_24 : d + 16#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have h8 : (d + 8 : Word) = d + 8#64 := rfl
  have ha1 : d + 8#64 + 8 = d + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : d + 16#64 + 8 = d + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h8, ha1, ha2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne24, MachineState.getMem_setMem_ne hne16,
      MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne8_24, MachineState.getMem_setMem_ne hne8_16,
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne16_24, MachineState.getMem_setMem_eq]
  · exact MachineState.getMem_setMem_eq
theorem simPre {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α} {P Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) (h : ∀ u a c, P u a c → Q u a ((ExecCost.mk k cyc 0 0).add c)) :
    SimRun image s ideal (k + m) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (by rintro u a c ⟨c', hp, _, rfl⟩ _; exact h u a c' hp)

theorem simPure {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} {Q : MachineState → α → ExecCost → Prop} (a : α)
    (hs : Steps image s k cyc t) (h : Q t a ⟨k, cyc, 0, 0⟩) : SimRun image s (pure a) k Q :=
  (SimRun.of_steps_val a hs).conseq le_rfl (by rintro u b c ⟨rfl, rfl, rfl⟩ _; exact h)

def RootInput (t : MachineState) (p : Node × Node) : Prop :=
  t.getMem 0x1010#64 = nodeLo0 p.1 ∧ t.getMem 0x1018#64 = nodeLo1 p.1 ∧
  t.getMem 0x1020#64 = nodeLo0 p.2 ∧ t.getMem 0x1028#64 = nodeLo1 p.2

def Cost (c : ExecCost) (k b : Nat) : Prop := c.cycles ≤ 130*c.blocks+k ∧ c.blocks = b ∧ c.calls = b
theorem costAdd {c d : ExecCost} {k b j n : Nat} (h : Cost c k b) (g : Cost d j n) :
    Cost (c.add d) (k+j) (b+n) := by
  unfold Cost at *
  simp only [ExecCost.add]
  omega
theorem costSteps (k cyc : Nat) : Cost ⟨k,cyc,0,0⟩ cyc 0 := ⟨by simp,rfl,rfl⟩
structure Context (s : MachineState) (p : Node × Node) (j : Nat) : Prop where
  x5 : s.getReg .x5 = 0#64
  x6 : s.getReg .x6 = header j
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  x21 : s.getReg .x21 = 5#64
  m8 : s.getMem 0x1008#64 = 0#64
  m48 : s.getMem 0x1030#64 = 0#64
  m56 : s.getMem 0x1038#64 = 0#64

structure Payload (s : MachineState) (j : Nat) (z : BitVec 256) : Prop where
  m0 : s.getMem 0x1000#64 = header j
  m16 : s.getMem 0x1010#64 = z.extractLsb' 0 64
  m24 : s.getMem 0x1018#64 = z.extractLsb' 64 64
  m32 : s.getMem 0x1020#64 = z.extractLsb' 128 64
  m40 : s.getMem 0x1028#64 = z.extractLsb' 192 64

def Frame (s t : MachineState) := RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t
theorem Frame.trans {s t u : MachineState} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨h.1.trans k.1 (fun _ x => x) (fun _ x => x), h.2.trans k.2⟩

theorem call (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SimRun im s (hQuery (repeatQ j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have he : hashInput s = repeatQ j z := by
    unfold repeatQ
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SimRun.of_hash hf h.x5 hv he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,rfl,rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

abbrev p0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1058#64))
  let e1 : E := (.ld (.c 0x1010#64))
  let e2 : E := (.bin .srl e1 (.c 19#64))
  let e3 : E := (.ld (.c 0x1020#64))
  let e4 : E := (.bin .srl e3 (.c 19#64))
  let e5 : E := (.bin .add e2 e4)
  let e6 : E := (.ld (.c 0x1018#64))
  let e7 : E := (.bin .remu e6 (.c 5#64))
  let e8 : E := (.ld (.c 0x1028#64))
  let e9 : E := (.bin .remu e8 (.c 5#64))
  let e10 : E := (.bin .add e7 e9)
  let e11 : E := (.bin .sll e10 (.c 1#64))
  let e12 : E := (.bin .add e5 e11)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.c 0x80003a00#64), r7 := e0, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r13 := e12, r14 := e11, r15 := e4, r16 := e9, r20 := (.bin .remu e12 (.c 5#64)), r21 := (.c 5#64) }, [(⟨none, 0x1028#64⟩, e0), (⟨none, 0x1020#64⟩, (.ld (.c 0x1050#64))), (⟨none, 0x1018#64⟩, (.ld (.c 0x1048#64))), (⟨none, 0x1010#64⟩, (.ld (.c 0x1040#64))), (⟨none, 0x1000#64⟩, (.c 0x80003a00#64)), (⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1008#64⟩, (.c 0#64))], []⟩, (.c 0x1084#64), .endOfCode, 33, 42⟩
theorem p0 : (symRun ⟨true⟩ (part 0 33) 0x1000#64 60) = some p0.res := by rfl
abbrev p34.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0x200000000#64))
  let e1 : E := (.bin .add (.reg .x12) (.c 24#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [(⟨(some (.reg .x10)), 40#64⟩, e2), (⟨(some (.reg .x10)), 32#64⟩, (.ld (.bin .add (.reg .x12) (.c 16#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.bin .add (.reg .x12) (.c 8#64)))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.reg .x12))), (⟨(some (.reg .x10)), 0#64⟩, e0)], [.valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some (.reg .x12)), 24#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x12)), 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some (.reg .x12)), 24#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some (.reg .x12)), 24#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some (.reg .x12)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .ne ⟨(some (.reg .x12)), 16#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x12)), 16#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some (.reg .x12)), 16#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨(some (.reg .x12)), 8#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .ne ⟨(some (.reg .x12)), 8#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .ne ⟨(some (.reg .x12)), 0#64⟩ ⟨(some (.reg .x10)), 0#64⟩, .valid ⟨(some (.reg .x12)), 0#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1030#64), .endOfCode, 12, 12⟩
theorem p34 : (symRun ⟨true⟩ (part 34 12) 0x1000#64 60) = some p34.res := by rfl

theorem first (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ho : HoutAt s z) :
    SimRun im s (hQuery (repeatQ 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight hc p0 rfl (by decide) s hp (by simp [Result.obligs,p0.res,Oblig.all]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 0 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem second (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (repeatQ 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straight hc p34 rfl (by decide) s hp (by
    simp [Result.obligs,p34.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 46 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 1 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩


theorem run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p) (ho : HoutAt s a) :
    SimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SimRun.splice (first hc s p a (hp.trans (BitVec.add_zero _).symm) hi ho) (by decide) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ h1
  refine SimRun.splice (second hc u p b pu hu ou) (by omega) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ h2
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := pack_run hc v p z pv hv.x12 hv.x20 hv.x21 ov
  refine (SimRun.of_steps_val _ st).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  refine ⟨pt,h12,key,fu.trans (fv.trans ⟨rt,mt⟩),?_⟩
  have g := costAdd cu (costAdd cv (costSteps n (n+15)))
  unfold Cost at *
  omega
#print axioms run

end Alias29.Images.Pk
