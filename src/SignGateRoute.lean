import SignGateBranch
import SignGateTarget

/-! Route all answers of the actual signer scan. TargetReady describes
the two precomputed marks, table and indexing constants. It survives
a rejected quotient or token, along with the tag-3 header and seed. -/

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire
open Uniform2752.Digest (Mark pick)
open DigestGate (ticks nextPC)
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {s t entry : MachineState} {i : Nat} {h : Hash} {mark : Mark}

theorem Frame.ready (f : Frame s t) (target : TargetReady s mark) : TargetReady t mark := by
  apply target.frame
  · intro r hr
    apply f.regs
    cases r <;> first | decide | exact absurd hr (by decide)
  · intro p hp
    exact f.mem _ ⟨by rintro rfl; exact absurd hp (by decide),
      by rintro rfl; exact absurd hp (by decide), .inr hp⟩

theorem Frame.advance_ready (f : Frame s t) (target : TargetReady s mark) (i : Nat) :
    TargetReady (advance t i) mark := by
  apply (f.ready target).frame
  · intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · intro p hp
    rfl

/-- After both comparisons the unmatched branch is at the counter
increment. The matched one is at the jump to the coordinates call. -/
theorem Ready.route (r : Ready entry h i s) (target : TargetReady s mark) (a : BitVec 256) :
    ∃ t, Steps image (reply s a) (59 + ticks a) (89 + ticks a) t ∧
      t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p := by
  obtain ⟨front, pc, out, f⟩ := r.parse a
  obtain ⟨u, compute, up, aim, regs, mem⟩ := target_run pc out (f.ready target)
  have code : CodeAt image u.pc DigestGate.test := by rw [up]; exact test_at
  have compare := DigestGate.dispatch code out (regs _ (by decide)) (regs _ (by decide)) aim
  rw [up] at compare
  exact ⟨_, (front.trans compute).trans compare, rfl, (f.target regs mem).setPC _,
    fun p => mem p⟩

/-- Including the scan HASH, a bad quotient uses 232 cycles to reach
the increment. A good quotient uses 233 to reach either branch. -/
theorem Ready.compare (r : Ready entry h i s) (target : TargetReady s mark) :
    let a := h (Alias29.Contest.SaltWire.index entry h i)
    ∃ t, t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (72 + ticks a)) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (231 + ticks a) 1 := by
  intro a
  obtain ⟨t, tail, pc, f, _⟩ := r.route target a
  refine ⟨t, pc, f, ?_⟩
  intro fuel
  have exec := r.call.execute h (fuel + (59 + ticks a))
  change evalWithAnswerFn h _ =
      (evalWithAnswerFn h (Riscv.execute image (fuel + (59 + ticks a))
        (reply s a))).charge 142 1 at exec
  rw [tail.execute, evalWithAnswerFn_map, charge_charge] at exec
  rw [show fuel + (59 + ticks a) + 1 + 12 = fuel + (72 + ticks a) by omega,
    show 142 + (89 + ticks a) = 231 + ticks a by omega] at exec
  exact exec

/-- Compression and ordinary prices in the fixed-hash interface. Even
a repeated salt answer incurs the full one-block charge. -/
theorem Ready.segment (r : Ready entry h i s) (target : TargetReady s mark) :
    let a := h (Alias29.Contest.SaltWire.index entry h i)
    FixedSegment image h (fun t => t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p) s 1 (101 + ticks a) := by
  intro a
  obtain ⟨t, tail, pc, f, mem⟩ := r.route target a
  rw [show 101 + ticks a = 12 + ((89 + ticks a) + 0) by omega]
  refine (r.call.fixed h).bind (b' := 0) ?_
  rintro u rfl
  exact .steps tail (.next ⟨pc, f, mem⟩)

#print axioms Frame.ready
#print axioms Frame.advance_ready
#print axioms Ready.route
#print axioms Ready.compare
#print axioms Ready.segment
end Alias29.U2752.Signer.Scan
