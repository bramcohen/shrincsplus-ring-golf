import TopHashCode

/-! The actual eight input words of each HT3 HASH, including the tree
word kept at 0x2008, and the four words returned at 0x2040. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

/-- The two 32-bit frame fields START and END occupy the same aligned word. -/
def nonce (s : MachineState) : Word :=
  let p := s.getMem (s.getReg .x4)
  ((extractWord32 p 1).zeroExtend 64 - (extractWord32 p 0).zeroExtend 64) >>> (5 : Nat)

def header (s : MachineState) := s.getMem (s.getReg .x4 + 32)

/-- Each triple element is stored in 24 bytes. Its third word contributes
to the header while its low two words form the payload. -/
def tipHeader (s : MachineState) : Word :=
  header s ||| (nonce s <<< (33 : Nat)) |||
  (s.getMem (triple s + 16) <<< (40 : Nat)) |||
  (s.getMem (triple s + 40) <<< (41 : Nat)) |||
  (s.getMem (triple s + 64) <<< (42 : Nat))

def tipWords (s : MachineState) : Nat → Word
  | 0 => tipHeader s
  | 1 => s.getMem 0x2008
  | 2 => s.getMem (triple s)
  | 3 => s.getMem (triple s + 8)
  | 4 => s.getMem (triple s + 24)
  | 5 => s.getMem (triple s + 32)
  | 6 => s.getMem (triple s + 48)
  | 7 => s.getMem (triple s + 56)
  | _ => 0

def pairWords (s : MachineState) : Nat → Word
  | 0 => header s
  | 1 => s.getMem 0x2008
  | 2 => s.getMem (s.getReg .x17)
  | 3 => s.getMem (s.getReg .x17 + 8)
  | 4 => s.getMem (s.getReg .x18)
  | 5 => s.getMem (s.getReg .x18 + 8)
  | _ => 0

def packet (w : Nat → Word) : Query := mkQuery 1 le_rfl w

def clobber : List Reg := [.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x19]

structure Frame (s t : MachineState) : Prop where
  regs : RegsPreserved clobber s t
  mem : ∀ p : Word, p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat → t.getMem p = s.getMem p
  tree : t.getMem 0x2008 = s.getMem 0x2008

variable {s t u : MachineState} {im : Image} {base : Word} {k : Nat} {w : Nat → Word}

theorem Frame.trans (f : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨fun r h => (g.regs r h).trans (f.regs r h), fun p h => (g.mem p h).trans (f.mem p h),
    g.tree.trans f.tree⟩

theorem Frame.ports (f : Frame s t) (h : Ports s) : Ports t :=
  ⟨(f.regs _ (by decide)).trans h.mode, (f.regs _ (by decide)).trans h.src,
   (f.regs _ (by decide)).trans h.bytes, (f.regs _ (by decide)).trans h.dst,
   (f.regs _ (by decide)).trans h.radix⟩

private theorem prepFrame (st : SymState) (s : MachineState) (pc : Word)
    (regs : regFilePreserved clobber st.regs = true)
    (mem : ∀ x ∈ st.mem, 0x2000 ≤ (x.1.eval s).toNat ∧ (x.1.eval s).toNat < 0x2040 ∧
      x.1.eval s ≠ 0x2008) : Frame s (st.toState s pc) := by
  refine ⟨SymState.regsPreserved regs s pc, ?_, memEval_frame _ _ _ (fun x hx => (mem x hx).2.2.symm)⟩
  intro p hp
  apply memEval_frame
  intro x hx eq
  rw [eq] at hp
  have := mem x hx
  omega

structure Call (im : Image) (s t : MachineState) (k : Nat) (w : Nat → Word) : Prop where
  prep : Steps im s k k t
  op : fetch im t = some (.base .ECALL)
  ports : Ports t
  input : hashInput t = packet w
  frame : Frame s t

theorem TipReady.call (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base) :
    Call im s (tipState s base) 30 (tipWords s) := by
  have f : Frame s (tipState s base) := by
    apply prepFrame _ _ _ rfl
    simp only [tip.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, h.src] <;> decide
  have ports := f.ports h.toPorts
  refine ⟨h.prep block pc, (CodeAt.fetch_at block 30 0x73 rfl _ rfl).trans decode_ecall,
    ports, ?_, f⟩
  apply hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ ports.src ports.bytes (by decide) (by decide)
  intro j hj
  simp only [tipState, SymState.toState_getMem, tip.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, h.src]
  interval_cases j <;> rfl

theorem PairReady.call_shared (h : PairReady s) (block : PairBlock im base) (pc : s.pc = base+136) :
    Call im s (pairState s base) 13 (pairWords s) := by
  have f : Frame s (pairState s base) := by
    apply prepFrame _ _ _ rfl
    simp only [pair.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, h.src] <;> decide
  have ports := f.ports h.toPorts
  refine ⟨h.prep_shared block pc, block.hash _ rfl,
    ports, ?_, f⟩
  apply hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ ports.src ports.bytes (by decide) (by decide)
  intro j hj
  simp only [pairState, SymState.toState_getMem, pair.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, h.src]
  interval_cases j <;> rfl

theorem PairReady.call (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136) :
    Call im s (pairState s base) 13 (pairWords s) :=
  h.call_shared (.full block) pc

theorem Call.valid (call : Call im s t k w) : hashArgumentsValid t = true :=
  hashArgumentsValid_of _ _ _ 1 call.ports.src call.ports.bytes call.ports.dst
    le_rfl (by decide) (by decide) (by decide) (by decide)

theorem Call.sim (call : Call im s t k w) :
    SimRun im s (hQuery (packet w)) (k+1)
      (fun u a c => u = writeHash t a ∧ c = ⟨k+1,k+130,1,1⟩) := by
  refine (SimRun.steps_then call.prep
    (SimRun.of_hash call.op call.ports.mode call.valid call.input)).conseq le_rfl ?_
  rintro u a c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  exact ⟨rfl, rfl⟩

end Alias29.U2752.TopHash
