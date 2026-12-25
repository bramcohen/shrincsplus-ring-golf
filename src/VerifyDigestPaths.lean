import VerifyDigestInput

/-! The digest precedes the verifier tail. Budget paths must cover
every answer. Issued paths use the same fixed hash as the suffix.
Both allow an ordinary instruction prefix that obtains the two salt words. -/

namespace Alias29.U2752.VerifyDigest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest.SaltWire
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

variable {im : Image} {z s : MachineState} {r : Salt} {input : Input size .verify}
  {k c : ℕ}

/-- Execute the prefix, the digest setup and the one-block HASH with
any remaining fuel. The next instruction is at the end of the block. -/
theorem Ready.execute (ready : Ready im input r s) (pre : Steps im z k c s) (h : Hash) :
    let a := h (msg r input.1)
    let u := after s a
    Post input s a u ∧ ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + 18 + k) z) =
      (evalWithAnswerFn h (Riscv.execute im fuel u)).charge (c + 147) 1 := by
  refine ⟨ready.post _, ?_⟩
  intro fuel
  rw [pre.execute (fuel + 18), evalWithAnswerFn_map, show fuel + 18 = fuel + 1 + 17 from rfl,
    ready.call.execute, charge_charge]
  rfl

theorem Ready.segment (ready : Ready im input r s) :
    Segment im (fun u => ∃ a, u = after s a ∧ Post input s a u) s 1 17 := by
  have q := ready.call.atHash
  have tail : Segment im (fun u => ∃ a, u = after s a ∧ Post input s a u)
      (atHash s) ((hashInput (atHash s)).blocks + 0) 0 :=
    .hash q.op q.mode q.valid (fun a => .next ⟨a, rfl, ready.post a⟩)
  rw [q.input, ready.call.one] at tail
  exact .steps ready.call.prep tail

/-- The remaining tail can depend on all 256 bits of the digest.
Only the caller's prefix and the 17 ordinary instructions count toward
the ordinary part of the digest budget. -/
theorem Ready.obligations (ready : Ready im input r s) (pre : Steps im z k c s)
    {plan : VerifyPlan} {rest budget : ℕ} (bound : c + 17 + rest ≤ budget)
    (next : ∀ a, Post input s a (after s a) →
      ∃ (col row : ℕ) (P : VerifyStages.Boundary) (tail : VerifyStages.Tail im plan col row P),
        P (after s a) ∧ tail.ordinary ≤ rest) :
    VerifyStages.Obligations im plan z budget := by
  refine ⟨_, 1, c + 17, rest, le_rfl, .steps pre ready.segment, bound, ?_⟩
  rintro _ ⟨a, rfl, facts⟩
  exact next a facts

/-- This is the prefix shape required by Issued.Verify once the caller
has put the issued salt in the two registers. -/
theorem Ready.issued (ready : Ready im input r s) (pre : Steps im z k c s)
    (h : Hash)
    (next : let a := h (msg r input.1)
            Post input s a (after s a) → Issued.Path h im False (Issued.Halt im) (after s a)) :
    Issued.Path h im False (fun x => Issued.QueryAt im (msg r input.1) x ∧
      Issued.Path h im False (Issued.Halt im) (writeHash x (h (msg r input.1)))) z :=
  .steps (pre.trans ready.call.prep) (.next ⟨ready.call.atHash, next (ready.post _)⟩)

#print axioms Ready.execute
#print axioms Ready.segment
#print axioms Ready.obligations
#print axioms Ready.issued
end Alias29.U2752.VerifyDigest
