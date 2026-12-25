import PathLoopCode

/-! §3.4. Place the sibling and current node in the order indicated
by the low bit. Supply every argument of the shared merge site. -/

namespace Alias29.U2752.PathLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open PathMerge
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

structure Input (pc addr : Word) (j n : Nat) (r : Row) (x : Node) (s : MachineState) : Prop where
  here : s.pc = pc
  ptr : s.getReg .x18 = addr
  index : s.getReg .x19 = BitVec.ofNat 64 j
  count : s.getReg .x20 = BitVec.ofNat 64 (n+1)
  fits : j < 2^64
  row : Stored s addr r
  node : Current s x

structure Advanced (s t : MachineState) (ptr : Word) (j n : Nat) : Prop extends Kept s t where
  ptr : t.getReg .x18 = ptr + 40
  index : t.getReg .x19 = BitVec.ofNat 64 (j/2)
  count : t.getReg .x20 = BitVec.ofNat 64 (n+1)

def extra (j : Nat) := if j % 2 = 0 then 0 else 9
def loadedRow (s : MachineState) (pc : Word) := reader.res.st.toState s (pc + 44)
def sortedPC (pc : Word) (j : Nat) := if j % 2 = 0 then pc + 84 else pc + 48

variable {s t : MachineState} {pc ptr : Word} {r : Row} {j n : Nat} {x : Node} {im : Image}

theorem Input.read (h : Input pc ptr j n r x s) (hc : Layout im pc) :
    Steps im s 11 11 (loadedRow s pc) := by
  have sub : CodeAt im pc readRow := by
    have run := CodeAt.sub hc.loop 0 11 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at run
    exact run
  have ok : reader.res.obligs s := by
    simp only [Result.obligs, reader.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.ptr]
    repeat' apply And.intro
    all_goals apply h.row.valid <;> decide
  have run := symRun_reloc reader rfl sub s h.here ok
  rw [show reader.res.pc.eval s = 0x1000#64 + 44#64 by rfl, bv_reloc_pc0] at run
  exact run

theorem Input.loaded (h : Input pc ptr j n r x s) :
    let t := loadedRow s pc
    Args t ⟨r.header,r.tree,x,r.sibling⟩ ∧ Advanced s t ptr j n ∧
      ((t.getReg .x6 == 0#64) = true ↔ j % 2 = 0) := by
  refine ⟨⟨?_, ?_, h.node.1, h.node.2.1, h.node.2.2, ?_, ?_, ?_⟩,
    ⟨⟨SymState.regsPreserved rfl _ _, fun _ _ => rfl⟩, ?_, ?_, h.count⟩, ?_⟩
  · change s.getMem (s.getReg .x18) = _
    rw [h.ptr, h.row.header]
  · change s.getMem (s.getReg .x18 + 8) = _
    rw [h.ptr, h.row.tree]
  · change s.getMem (s.getReg .x18 + 16) = _
    rw [h.ptr, h.row.lo]
  · change s.getMem (s.getReg .x18 + 24) = _
    rw [h.ptr, h.row.hi]
  · change s.getMem (s.getReg .x18 + 32) = _
    rw [h.ptr, h.row.bit]
  · change s.getReg .x18 + 40 = _
    rw [h.ptr]
  · change s.getReg .x19 >>> (1 : Nat) = _
    apply BitVec.eq_of_toNat_eq
    rw [h.index, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt h.fits, bv_ofNat_toNat_of_lt (by have := h.fits; omega)]
  · change (s.getReg .x19 &&& 1#64 == 0#64) = true ↔ _
    rw [h.index, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and, bv_ofNat_toNat_of_lt h.fits]
    change j &&& (2^1-1) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]

theorem Input.dispatch (h : Input pc ptr j n r x s) (hc : Layout im pc) :
    Steps im s 12 12 ((loadedRow s pc).setPC (sortedPC pc j)) := by
  have op : fetch im (loadedRow s pc) = some (.base (.BEQ .x6 .x0 40#13)) :=
    CodeAt.fetch_at hc.loop 11 0x02030463 rfl _ rfl
  have action : ordinaryStep (loadedRow s pc) (.base (.BEQ .x6 .x0 40#13)) =
      some ((loadedRow s pc).setPC (sortedPC pc j)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, sortedPC,
      show (loadedRow s pc).pc = pc + 44#64 by rfl,
      show (loadedRow s pc).getReg .x0 = 0#64 by rfl, if_true, h.loaded.2.2, BitVec.add_assoc]
    by_cases e : j % 2 = 0 <;> simp [e]
    rfl
  exact (h.read hc).trans (.step op action (.refl _))

theorem Layout.site (h : Layout im pc) (here : t.pc = pc + 84) {p : Pair} (args : Args t p) :
    Site im t p := by
  have op : fetch im t = some (.base (.JAL .x1 (BitVec.ofNat 21 (2^21-200)))) :=
    CodeAt.fetch_at h.loop 21 0xf39ff0ef rfl t here
  refine ⟨args, _, op, ?_⟩
  rw [here, BitVec.add_assoc]
  exact h.merge

theorem Input.prepare (h : Input pc ptr j n r x s) (hc : Layout im pc) :
    ∃ t, Steps im s (12 + extra j) (12 + extra j) t ∧ t.pc = pc+84 ∧
      Advanced s t ptr j n ∧ Site im t (r.pair j x) := by
  obtain ⟨args, next, _⟩ := h.loaded
  have ready := h.dispatch hc
  by_cases e : j % 2 = 0
  · rw [extra, if_pos e, Row.pair, if_pos e]
    rw [sortedPC, if_pos e] at ready
    exact ⟨_, ready, rfl, ⟨⟨next.regs,next.mem⟩, next.ptr,next.index,next.count⟩,
      hc.site rfl args⟩
  · rw [extra, if_neg e, Row.pair, if_neg e]
    rw [sortedPC, if_neg e] at ready
    let u := (loadedRow s pc).setPC (pc + 48)
    have sw : CodeAt im (pc+48) swap := CodeAt.sub hc.loop 12 9 (by decide)
    have flipSteps := symRun_reloc flip rfl sw u rfl trivial
    rw [show flip.res.pc.eval u = 4132#64 by rfl, bv_reloc_off pc 48 4132#64 84#64
      (by decide)] at flipSteps
    obtain ⟨a,b,c,d,f,g,i,k⟩ := args
    refine ⟨_, ready.trans flipSteps, rfl, ⟨⟨?_,next.mem⟩, next.ptr, next.index, next.count⟩,
      hc.site rfl ⟨a,b,g,i,k,c,d,f⟩⟩
    have regs := SymState.regsPreserved (st := flip.res.st) (clob := scratch) rfl u (pc+84)
    intro z hz
    exact (regs z hz).trans (next.regs z hz)

#print axioms Input.prepare
end Alias29.U2752.PathLoop
