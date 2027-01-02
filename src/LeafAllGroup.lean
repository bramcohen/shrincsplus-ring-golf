import LeafAllLeaves

/-! Coefficient conversion and all leaves of one complete HT3 group. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat}

def groupSteps (m : Mode) (g : Nat) :=
  conversionSteps g + (ordinarySteps m g * LeafMark.size g + extra g)
def groupCycles (m : Mode) (g : Nat) :=
  conversionCycles g + (ordinaryCycles m g * LeafMark.size g + extra g)
def groupCalls (g : Nat) := 923 * LeafMark.size g
def groupRegs := conversionRegs ++ leafRegs

structure Group (m : Mode) (h : Hash) (s t : MachineState) (g : Nat) : Prop where
  pc : t.pc = afterPC m g (s.getReg .x1)
  dst : t.getReg .x3 = triples (12*g+LeafMark.size g)
  leaf : t.getReg .x4 = BitVec.ofNat 64 (12*g+LeafMark.size g)
  ports : Ports t
  regs : RegsPreserved groupRegs s t
  frame : ∀ p, LeafPoly.OutsideCoeffs p → OutsideLeaves m g 0 p → t.getMem p = s.getMem p
  exports : ∀ j < LeafMark.size g, Written m h t g j
  trace : ∃ u, Converted m s u g ∧ Finished m h u t g 0

/-- The PRF has already returned. Conversion runs once per group, and
the last branch uses the actual leaf count, including group 34. -/
theorem group (entry : CoeffEntry m s g) (hg : g < 35) (h : Hash) :
    ∃ t, Runs m h s t (groupSteps m g) (groupCycles m g) (groupCalls g) ∧ Group m h s t g := by
  obtain ⟨u, setup, q⟩ := convert entry
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have count : LeafMark.size g - 1 + 1 = LeafMark.size g := by omega
  obtain ⟨t, path, finish⟩ := leaves (LeafMark.size g - 1) q.first (by omega) h
  rw [count] at path
  refine ⟨t, price_eq (join (steps setup) path) rfl rfl (Nat.zero_add _),
    by rw [finish.pc, q.regs .x1 (by decide)], finish.dst, finish.leaf, finish.ports,
    q.regs.trans finish.regs (by decide) (by decide), ?_,
    fun j bound => finish.exports j (Nat.zero_le _) bound, u, q, finish⟩
  exact fun p ha hb => (finish.frame p hb).trans (q.frame p ha)

theorem Group.next (q : Group m h s t g) (hg : g < 34) :
    t.pc = m.group ∧ t.getReg .x3 = triples (12*(g+1)) ∧
      t.getReg .x4 = BitVec.ofNat 64 (12*(g+1)) := by
  rw [q.pc, afterPC, if_pos hg, q.dst, q.leaf, full_size hg, Nat.mul_succ]
  exact ⟨rfl,rfl,rfl⟩

theorem Group.ret (q : Group m h s t 34) :
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = triples 412 ∧ t.getReg .x4 = 412 :=
  ⟨q.pc,q.dst,q.leaf⟩

/-- Concrete group sizes, costs and HASH blocks, including conversion. -/
theorem full_prices (hg : g < 34) :
    groupSteps .keygen g = 853369 ∧ groupCycles .keygen g = 2536933 ∧
    groupSteps .sign g = 910165 ∧ groupCycles .sign g = 2593765 ∧ groupCalls g = 11076 := by
  simp only [groupSteps, groupCycles, groupCalls, conversionSteps, conversionCycles,
    ordinarySteps, ordinaryCycles, extra, digits, limbs, full_size hg, if_pos hg]
  decide

theorem short_prices :
    groupSteps .keygen 34 = 196898 ∧ groupCycles .keygen 34 = 717878 ∧
    groupSteps .sign 34 = 215830 ∧ groupCycles .sign 34 = 736822 ∧ groupCalls 34 = 3692 := by
  decide

end Alias29.U2752.LeafAll
