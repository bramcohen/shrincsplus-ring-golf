import KeyExitSteps
import EvaluatedPrefixHalt
import IssuedSignatures
import VerificationStages

/-! The same comparison closes the verifier budget on arbitrary inputs
and supplies a successful exit on the equal-key path for issued signatures.
Deriving the packed key and preserving the supplied key are caller duties. -/

namespace Alias29.U2752.KeyExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv

structure Ready (im : Image) (computed supplied : PublicKey) (s : MachineState) : Prop where
  here : CodeAt im s.pc code
  key : Stored s supplied
  buf : Packed s computed

variable {im kg sg vf : Image} {s t : MachineState} {computed supplied : PublicKey} {k : ℕ}

theorem Ready.of_initial (input : Input size .verify) (fits : vf.byteSize < MAX_PROGRAM_BYTES)
    (here : CodeAt vf s.pc code) (buf : Packed s computed)
    (keep : ∀ a : Word, a = 32 ∨ a = 40 →
      s.getMem a = (initialState (submission kg sg vf) .verify input).getMem a) :
    Ready vf computed input.2.1 s :=
  ⟨here, (Stored.initial (kg := kg) (sg := sg) input fits).keep
    (keep 32 (.inl rfl)) (keep 40 (.inr rfl)), buf⟩

/-- Include the final ECALL in the exact cost and outcome. -/
theorem Done.execute (d : Done im s t k computed supplied) (h : Hash) (fuel : ℕ) :
    evalWithAnswerFn h (Riscv.execute im (fuel + 1 + k) s) =
      ⟨if computed = supplied then .success else .failure, t, k + 1, 0⟩ := by
  rw [evaluated_prefix_halt d.steps h fuel d.halt d.mode, d.status]
  split <;> rfl

theorem Done.segment (d : Done im s t k computed supplied) :
    Segment im (fun _ => False) s 0 (k + 1) :=
  .steps d.steps (.stop d.halt (by rw [d.mode]; rfl))

/-- A mismatch is a deliberate nonzero HALT. An equal-key path needs
no permission to reject. -/
theorem Done.path (d : Done im s t k computed supplied) (h : Hash) {reject : Prop}
    (allow : computed ≠ supplied → reject) :
    Issued.Path h im reject (Issued.Halt im) s := by
  apply Issued.Path.steps d.steps
  by_cases equal : computed = supplied
  · exact .next ⟨d.halt, d.mode, by rw [d.status, if_pos equal]; rfl⟩
  · exact .stop (allow equal) d.halt (by rw [d.mode]; rfl)
      (fun _ => by rw [d.status, if_neg equal]; decide)

theorem Ready.issued (entry : Ready im supplied supplied s) (h : Hash) :
    Issued.Path h im False (Issued.Halt im) s := by
  obtain ⟨_, d⟩ := run entry.here entry.key entry.buf
  exact d.path h fun ne => ne rfl

/-- Fit the last stage of VerifyStages.Tail. The caller still supplies
the root computation within the three-block allowance. Both exits add
ten ordinary cycles and zero blocks. -/
def finish {A : VerifyStages.Boundary}
    (caller : VerifyStages.Stage im A (fun s => ∃ pk, Ready im pk supplied s) 3) :
    VerifyStages.Stage im A (fun _ => False) 3 where
  blocks := caller.blocks
  ordinary := caller.ordinary + 10
  fits := caller.fits
  run s hs := by
    refine (caller.run s hs).bind (b' := 0) (o' := 10) ?_
    rintro u ⟨_, ready⟩
    obtain ⟨_, d⟩ := KeyExit.run ready.here ready.key ready.buf
    exact d.segment

/-- Reduce the issued verifier suffix to reaching the packed key.
The prefix and continuation use the same fixed hash. -/
theorem verify {Salt Body : Type} (kg sg vf : Image) (w : Issued.Wire 2752 Salt Body)
    (h : Hash) (m : Message) (pk : PublicKey) (ask : Salt → Query) (valid : Body → BitVec 256 → Prop)
    (reach : ∀ buf b, w.parse buf = some b → valid b (h (ask (w.salt buf))) →
      Issued.Path h vf False (fun x =>
        Issued.QueryAt vf (ask (w.salt buf)) x ∧
        Issued.Path h vf False (Ready vf pk pk) (writeHash x (h (ask (w.salt buf)))))
        (initialState (submission kg sg vf) .verify (m, pk, buf))) :
    Issued.Verify (submission kg sg vf) w h m pk ask valid := by
  intro buf b parse ok
  apply (reach buf b parse ok).bind
  rintro x ⟨query, suffix⟩
  exact .next ⟨query, suffix.bind fun _ ready => ready.issued h⟩

#print axioms Ready.of_initial
#print axioms Done.execute
#print axioms Done.segment
#print axioms Done.path
#print axioms Ready.issued
#print axioms finish
#print axioms verify
end Alias29.U2752.KeyExit

-- rss41002
