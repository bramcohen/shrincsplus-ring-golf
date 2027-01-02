import TopHashPacket

/-! Both HT3 paths converge at reduce with x19 = 56. The four little-endian
reply words stay in memory. The first three supply the 120 low bits and
the base-131 digit used by the following entry stores. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

def mid (a : BitVec 256) := (a.extractLsb' 64 64 <<< (8 : Nat)) >>> (8 : Nat)
def digit (a : BitVec 256) := rv64_remu (a.extractLsb' 128 64) 131
def high (a : BitVec 256) := (digit a <<< (56 : Nat)) ||| mid a

structure Answer (t : MachineState) (a : BitVec 256) : Prop extends Ports t where
  words : ∀ j < 4, t.getMem (0x2040 + BitVec.ofNat 64 (8*j)) = a.extractLsb' (64*j) 64

structure Parsed (s t : MachineState) (a : BitVec 256) (l r : Word) : Prop
    extends Answer t a, Frame s t where
  x13 : t.getReg .x13 = a.extractLsb' 0 64
  x14 : t.getReg .x14 = mid a
  x15 : t.getReg .x15 = high a
  left : t.getReg .x17 = l
  right : t.getReg .x18 = r
  shift : t.getReg .x19 = 56

variable {s t u : MachineState} {im : Image} {base : Word} {k : Nat} {w : Nat → Word}

theorem Call.answer (call : Call im s t k w) (a : BitVec 256) :
    Answer (writeHash t a) a ∧ Frame s (writeHash t a) := by
  refine ⟨⟨⟨call.ports.mode, call.ports.src, call.ports.bytes,
    call.ports.dst, call.ports.radix⟩, ?_⟩, call.frame.trans ⟨fun _ _ => rfl, ?_, ?_⟩⟩
  · intro j hj
    rw [writeHash, call.ports.dst]
    interval_cases j <;> rfl
  · intro p hp
    rw [writeHash, call.ports.dst]
    simp only [MachineState.getMem_setPC, MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
  · rw [writeHash, call.ports.dst]; rfl

def parsed (t : MachineState) (b : Word) := reduce.res.st.toState t (b+236)

private theorem parse {a : BitVec 256} (here : PairBlock im base)
    (pc : t.pc = base+196) (ans : Answer t a) (shift : t.getReg .x19 = 56) (f : Frame s t) :
    Steps im t 10 13 (parsed t base) ∧
    Parsed s (parsed t base) a (t.getReg .x17) (t.getReg .x18) := by
  have valid : reduce.res.obligs t := by
    simp only [Result.obligs, reduce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ans.dst]
    decide
  have run := symRun_reloc reduce rfl here.reduce t pc valid
  rw [bv_reloc_off _ _ _ 236 (by simp [reduce.res, E.eval])] at run
  have result : Frame t (parsed t base) := ⟨SymState.regsPreserved rfl t _, fun _ _ => rfl, rfl⟩
  have w0 : t.getMem (t.getReg .x12) = a.extractLsb' 0 64 := by
    rw [ans.dst]
    exact ans.words 0 (by decide)
  have w1 : t.getMem (t.getReg .x12 + 8#64) = a.extractLsb' 64 64 := by
    rw [ans.dst]
    exact ans.words 1 (by decide)
  have w2 : t.getMem (t.getReg .x12 + 16#64) = a.extractLsb' 128 64 := by
    rw [ans.dst]
    exact ans.words 2 (by decide)
  have amount : (64#64 - t.getReg .x19).toNat % 64 = 8 := by rw [shift]; rfl
  have offset : (t.getReg .x19).toNat % 64 = 56 := by rw [shift]; rfl
  refine ⟨run, ⟨⟨result.ports ans.toPorts, ans.words⟩, f.trans result,
    w0, ?_, ?_, rfl, rfl, shift⟩⟩
  · simp only [parsed, SymState.toState_getReg, reduce.res, RegFile.get, E.eval, BinOp.eval,
      w1, amount]
    rfl
  · simp only [parsed, SymState.toState_getReg, reduce.res, RegFile.get, E.eval, BinOp.eval,
      ans.radix, w1, w2, amount, offset]
    rfl

private theorem tailFrame (st : SymState) (t : MachineState) (b : Word)
    (regs : regFilePreserved clobber st.regs = true) (mem : st.mem = []) :
    Frame t (st.toState t b) :=
  ⟨SymState.regsPreserved regs t b, fun p _ => SymState.memEq_of_nil mem t b p,
    SymState.memEq_of_nil mem t b _⟩

def tipResult (s : MachineState) (base : Word) (a : BitVec 256) :=
  parsed (tipTail.res.st.toState (writeHash (tipState s base) a) (base+196)) base

def pairResult (s : MachineState) (base : Word) (a : BitVec 256) :=
  parsed (pairTail.res.st.toState (writeHash (pairState s base) a) (base+196)) base

theorem TipReady.reply (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base)
    (a : BitVec 256) :
    Steps im (writeHash (tipState s base) a) 13 16 (tipResult s base a) ∧
    (tipResult s base a).pc = base+236 ∧ Parsed s (tipResult s base a) a (nonce s) 0 := by
  let t := writeHash (tipState s base) a
  let u := tipTail.res.st.toState t (base+196)
  obtain ⟨ans, f⟩ := (h.call block pc).answer a
  have start : t.pc = base + 124 := by
    change base + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have step := symRun_reloc tipTail rfl (CodeAt.sub block 31 3 (by decide)) t start True.intro
  rw [bv_reloc_off _ _ _ 196 (by simp [tipTail.res, E.eval])] at step
  have g : Frame t u := tailFrame _ _ _ rfl rfl
  have ready : Answer u a := ⟨g.ports ans.toPorts, ans.words⟩
  obtain ⟨run,result⟩ := parse (.full block) rfl ready rfl (f.trans g)
  exact ⟨step.trans run, rfl, result⟩

theorem PairReady.reply_shared (h : PairReady s) (block : PairBlock im base) (pc : s.pc = base+136)
    (a : BitVec 256) :
    Steps im (writeHash (pairState s base) a) 11 14 (pairResult s base a) ∧
    (pairResult s base a).pc = base+236 ∧
    Parsed s (pairResult s base a) a (s.getReg .x17) (s.getReg .x18) := by
  let t := writeHash (pairState s base) a
  let u := pairTail.res.st.toState t (base+196)
  obtain ⟨ans, f⟩ := (h.call_shared block pc).answer a
  have start : t.pc = base + 192 := by
    change base + 188 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have step := symRun_reloc pairTail rfl block.tail t start True.intro
  rw [bv_reloc_off _ _ _ 196 (by simp [pairTail.res, E.eval])] at step
  have g : Frame t u := tailFrame _ _ _ rfl rfl
  have ready : Answer u a := ⟨g.ports ans.toPorts, ans.words⟩
  obtain ⟨run,result⟩ := parse block rfl ready rfl (f.trans g)
  exact ⟨step.trans run, rfl, result⟩

theorem PairReady.reply (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136)
    (a : BitVec 256) :
    Steps im (writeHash (pairState s base) a) 11 14 (pairResult s base a) ∧
    (pairResult s base a).pc = base+236 ∧
    Parsed s (pairResult s base a) a (s.getReg .x17) (s.getReg .x18) :=
  h.reply_shared (.full block) pc a

theorem TipReady.sim (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base) :
    SimRun im s (hQuery (packet (tipWords s))) 44 (fun t a c =>
      t.pc = base+236 ∧ Parsed s t a (nonce s) 0 ∧ c = ⟨44,176,1,1⟩) := by
  refine SimRun.then_steps_var (M := 13) (h.call block pc).sim ?_
  rintro _ a _ ⟨rfl,rfl⟩ _
  obtain ⟨run, next, result⟩ := h.reply block pc a
  exact ⟨_,_,_, le_rfl, run, next, result, rfl⟩

theorem PairReady.sim (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136) :
    SimRun im s (hQuery (packet (pairWords s))) 25 (fun t a c =>
      t.pc = base+236 ∧ Parsed s t a (s.getReg .x17) (s.getReg .x18) ∧ c = ⟨25,157,1,1⟩) := by
  refine SimRun.then_steps_var (M := 11) (h.call block pc).sim ?_
  rintro _ a _ ⟨rfl,rfl⟩ _
  obtain ⟨run, next, result⟩ := h.reply block pc a
  exact ⟨_,_,_, le_rfl, run, next, result, rfl⟩

end Alias29.U2752.TopHash
