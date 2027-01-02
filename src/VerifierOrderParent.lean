import VerifierOrderDraw

/-! The other two sites lead to an inline parent merge. Execute through
setup of its HASH, including the six instructions forming the address. -/
namespace Alias29.U2752.Verifier.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.Startup
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def beforeHash := (parent.drop 13).take 24
abbrev packet.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x17) (.c 1#64))
  let e1 : E := (.bin .or e0 (.reg .x14))
  let e2 : E := (.bin .sll e1 (.c 40#64))
  let e3 : E := (.bin .srl (.reg .x22) (.c 1#64))
  let e4 : E := (.bin .sll e3 (.c 16#64))
  let e5 : E := (.bin .or (.reg .x26) e4)
  let e6 : E := (.bin .sll (.reg .x28) (.c 28#64))
  let e7 : E := (.bin .or e5 e6)
  let e8 : E := (.bin .or e2 e7)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.c 0x1000#64), r7 := e8, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r22 := e3 }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.reg .x16)), (⟨none, 0x1020#64⟩, (.reg .x15)), (⟨none, 0x1018#64⟩, (.reg .x13)), (⟨none, 0x1010#64⟩, (.reg .x12)), (⟨none, 0x1008#64⟩, (.reg .x27)), (⟨none, 0x1000#64⟩, e8)], []⟩, (.c 0x105c#64), .fuel, 23, 23⟩
theorem packet : (symRun {} (beforeHash.take 23) 4096 23) = some packet.res := by rfl

def header (s : MachineState) : Word :=
  (s.getReg .x26 ||| ((s.getReg .x22 >>> 1) <<< 16)) ||| (s.getReg .x28 <<< 28)

def words (s : MachineState) (p : Pair) : ℕ → Word
  | 0 => header s
  | 1 => s.getReg .x27
  | 2 => nodeLo0 p.1
  | 3 => nodeLo1 p.1
  | 4 => nodeLo0 p.2
  | 5 => nodeLo1 p.2
  | _ => 0

structure AtParent (s t : MachineState) (p : Pair) : Prop where
  pc : t.pc = s.pc + 372
  op : fetch image t = some (.base .ECALL)
  mode : t.getReg .x5 = 0
  src : t.getReg .x10 = 4096
  bytes : t.getReg .x11 = 64
  dst : t.getReg .x12 = 4160
  valid : hashArgumentsValid t = true
  stored : ∀ j < 8, t.getMem (4096 + BitVec.ofNat 64 (8*j)) = words s p j
  index : t.getReg .x22 = s.getReg .x22 >>> 1
  next : t.getReg .x24 = s.getReg .x24 + 32
  regs : RegsPreserved (.x22 :: changed) s t
  mem : ∀ a : Word, a.toNat < 4096 ∨ 4160 ≤ a.toNat → t.getMem a = s.getMem a

variable {s t : MachineState} {p : Pair}

private theorem parentAt (d : Done s t p) (climb : s.pc = 7464 ∨ s.pc = 11264) :
    CodeAt image t.pc beforeHash := by
  rw [d.pc]
  generalize s.pc = pc at climb ⊢
  rcases climb with rfl | rfl
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

/-- The parent setup shifts the index and writes just the 64-byte
input buffer. No assumptions on the address fields are required. -/
theorem Done.parent_call (d : Done s t p) (climb : s.pc = 7464 ∨ s.pc = 11264) :
    ∃ u, Steps image t 23 23 u ∧ AtParent s u p := by
  have code := parentAt d climb
  have sub := CodeAt.sub code 0 23 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at sub
  have run := symRun_reloc packet rfl sub t rfl trivial
  rw [show packet.res.pc.eval t = 4096#64 + 92#64 by rfl, bv_reloc_pc0] at run
  let u := packet.res.st.toState t (t.pc + 92)
  refine ⟨u, run, ?_, (CodeAt.fetch_at code 23 0x73#32 rfl u rfl).trans decode_ecall,
    rfl, rfl, rfl, rfl, hashArgumentsValid_of _ 4096 4160 1 rfl rfl rfl le_rfl
      (by decide) (by decide) (by decide) (by decide), ?_, ?_, d.next, ?_, ?_⟩
  · change t.pc + 92 = _
    rw [d.pc, BitVec.add_assoc]
    rfl
  · have first : (((t.getReg .x17 <<< 1) ||| t.getReg .x14) <<< 40) ||| header t = header s := by
      rw [d.left, d.right, header, d.regs .x26 (by decide), d.regs .x22 (by decide),
        d.regs .x28 (by decide)]
      exact BitVec.zero_or
    intro j hj
    interval_cases j
    exacts [first, d.regs .x27 (by decide), d.lo0, d.hi0, d.lo1, d.hi1, rfl, rfl]
  · change t.getReg .x22 >>> 1 = _
    rw [d.regs .x22 (by decide)]
  · exact d.regs.trans (SymState.regsPreserved (clob := .x22 :: changed)
      (st := packet.res.st) (by decide) t _) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
  · intro a ha
    have bounds : ∀ kv ∈ packet.res.st.mem,
        4096 ≤ (kv.1.eval t).toNat ∧ (kv.1.eval t).toNat < 4160 := by simp [packet.res, Addr.eval]
    rw [← d.mem]
    unfold u
    rw [SymState.toState_getMem]
    apply memEval_frame
    intro kv hk eq
    have := bounds kv hk
    rw [eq] at ha
    omega

theorem AtParent.input (a : AtParent s t p) : hashInput t = mkQuery 1 le_rfl (words s p) :=
  hashInput_eq_mkQuery t 4096 1 le_rfl _ a.src a.bytes (by decide) (by decide) a.stored

#print axioms Done.parent_call
#print axioms AtParent.input
end Alias29.U2752.Verifier.Order
