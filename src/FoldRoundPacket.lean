import FoldRoundCode

/-! Run the seven ordinary instructions that finish the selected
template. Show that the resulting HASH reads the expected eight words. -/

namespace Alias29.U2752.FoldRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

def live (s : MachineState) (x : Node) :=
  Represents (s.getReg .x6) (s.getReg .x7) (s.getReg .x31) x

/-- Live registers between calls, before the selector sets x10. -/
structure ChainState (s : MachineState) (p : Address) (st left : Nat) (x : Node)
    (row : Option Word := none) : Prop where
  node : live s x
  mode : s.getReg .x5 = 0#64
  len : s.getReg .x11 = 64#64
  dst : s.getReg .x12 = 4160#64
  hdr : s.getReg .x13 = p.header st
  count : s.getReg .x16 = counter row left
  radix : s.getReg .x29 = 131#64
  delta : s.getReg .x30 = 0x200000000#64

/-- One selected template and a nonempty chain. x16 represents the
current round and the `n` rounds to follow it. -/
structure Args (s : MachineState) (p : Address) (st n : Nat) (x : Node) (k : Nat)
    (t : Pair) (row : Option Word := none) : Prop extends ChainState s p st (n+1) x row where
  slot_lt : k < 10
  step_lt : st + (n+1) < 128
  template : Template s k p.tree t
  src : s.getReg .x10 = slot k 8

variable {im : Image} {s : MachineState} {p : Address} {st n k : Nat} {x : Node} {t : Pair}
  {row : Option Word}

def ready (s : MachineState) := pre.res.st.toState s (s.pc + 28#64)

theorem slot_add (k a b : Nat) : slot k a + BitVec.ofNat 64 b = slot k (a+b) := by
  rw [slot, slot, bv_ofNat_add, Nat.add_assoc]

theorem writes (src : s.getReg .x10 = slot k 8) (w : Word) :
    (ready s).getMem w =
      if w = slot k 32 then s.getReg .x7
      else if w = slot k 24 then s.getReg .x6
      else if w = slot k 8 then
        s.getReg .x13 ||| (s.getMem (slot k 0) ||| (s.getReg .x31 <<< (40 : Nat)))
      else s.getMem w := by
  have back : slot k 8 + 18446744073709551608#64 = slot k 0 := by
    rw [← slot_add k 0 8, BitVec.add_assoc]
    exact BitVec.add_zero _
  simp only [ready, SymState.toState_getMem, pre.res, memEval, Addr.eval, E.eval, src,
    BinOp.eval, back, BitVec.add_zero]
  rw [show slot k 8 + 24#64 = slot k 32 from slot_add k 8 24,
      show slot k 8 + 16#64 = slot k 24 from slot_add k 8 16]
  rfl

theorem packet (args : Args s p st n x k t row) : hashInput (ready s) = p.query st x t := by
  have hk := args.slot_lt
  have bound : (slot k 8).toNat + 64 * 1 < 2^64 := by
    rw [slot, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have align : (slot k 8).toNat % 8 = 0 := by
    rw [slot, bv_ofNat_toNat_of_lt (by omega)]
    omega
  apply hashInput_eq_mkQuery (ready s) (slot k 8) 1 le_rfl _ args.src args.len align bound
  intro j hj
  obtain ⟨lo, mid, hi⟩ := args.node.parts
  have hdr : s.getReg .x13 ||| (s.getMem (slot k 0) ||| (s.getReg .x31 <<< (40 : Nat))) =
      p.words st x t 0 := by
    rw [args.hdr, args.template.bits, hi, header_word p (by have := args.step_lt; omega)]
  have distinct {a b : Nat} (ha : a ≤ 64) (hb : b ≤ 64) : slot k a = slot k b ↔ a = b := by
    rw [← BitVec.toNat_inj, slot, slot, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [slot_add, writes args.src]
  interval_cases j <;>
    simp (disch := decide) only [distinct, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
      if_neg, if_true]
  exacts [hdr, args.template.indexWord, lo, mid, args.template.left0, args.template.left1,
    args.template.right0, args.template.right1]

theorem prepare (hc : CodeAt im s.pc (body row)) (args : Args s p st n x k t row) :
    Steps im s 7 7 (ready s) ∧ fetch im (ready s) = some (.base .ECALL) ∧
    (ready s).getReg .x5 = 0 ∧ hashArgumentsValid (ready s) = true ∧
    hashInput (ready s) = p.query st x t := by
  have hk := args.slot_lt
  have sub : CodeAt im s.pc pack := by
    have u := CodeAt.sub hc 0 7 (by change 7 ≤ 19; decide)
    rw [Nat.mul_zero, BitVec.add_zero] at u
    exact u
  have ok : pre.res.obligs s := by
    simp only [Result.obligs, pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, args.src]
    interval_cases k <;> decide
  have run := symRun_reloc pre rfl sub s rfl ok
  rw [show pre.res.pc.eval s = 0x1000#64 + 28#64 by rfl, bv_reloc_pc0] at run
  refine ⟨run, (CodeAt.fetch_at hc 7 0x73#32 rfl _ rfl).trans decode_ecall,
    args.mode, ?_, packet args⟩
  apply hashArgumentsValid_of (ready s) (slot k 8) 4160 1 args.src args.len args.dst le_rfl
  all_goals interval_cases k <;> decide

#print axioms slot_add
#print axioms writes
#print axioms packet
#print axioms prepare
end Alias29.U2752.FoldRound
