import SignLogImage2752
import Assembly2752

/-!
# The submission with the failure-log signer

`sub_admission` and `sub_bytes` check the new image combination. Keygen and
verification use the original code, layout and inputs. Their entire oracle
programs agree, including output, cycles and compressions. `keyEvidence`
also transports the local keygen proof through its final HASH calls.

`certificate_of_paths` leaves the machine, average and security evidence
on `SignerLog.sub` as inputs. No equality of signer runs is assumed.
-/

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
open VerifyStages
set_option autoImplicit false

theorem sub_signature : sub.sizes.signature = 2752 := rfl

private theorem add_sizes (k s v : ℕ)
    (hk : k = 2856) (hs : s = 72984) (hv : v = 114992) :
    k + s + v = 190832 := by rw [hk, hs, hv]

theorem sub_bytes :
    (sub.image .keygen).byteSize + (sub.image .sign).byteSize +
      (sub.image .verify).byteSize = 190832 :=
  add_sizes (sub.image .keygen).byteSize (sub.image .sign).byteSize
    (sub.image .verify).byteSize Keygen.Image2752.lengths.2.1 bytes Verifier.facts.1

theorem sub_admission : sub.Admission :=
  (admission_iff _ _ _).mpr ⟨Keygen.Image2752.valid.1, size_lt_limit, Verifier.valid.1⟩

theorem sub_cycle_limit : cycleBound ≤ sub.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  images2752_cycle_limit

/-- The keygen image and the two key offsets are unchanged. -/
theorem keygen_run (sk : SecretKey) : sub.run .keygen sk = images2752.run .keygen sk :=
  Keygen.same_keygen key_same rfl rfl sk

/-- The loader and output reader use only the common sizes and layout and
the verifier image. Keep the images abstract while unfolding the run. -/
private theorem same_verify {sz : Sizes} {lay : Layout} {a b : Program → Image}
    (same : a .verify = b .verify) (input : ShrincsGolf.Input sz .verify) :
    (Submission.mk sz lay a).run .verify input = (Submission.mk sz lay b).run .verify input := by
  simp only [Submission.run, initialState, same]

theorem verify_run (input : ShrincsGolf.Input sub.sizes .verify) :
    sub.run .verify input = images2752.run .verify input :=
  same_verify (lay := layout) verify_same input

/-- The honest experiment also executes the signer. Project the keygen marginal
before substituting the unchanged keygen program. -/
theorem keygen_moment (sk : SecretKey) :
    sub.budgetMoment sk .keygen BUDGET_KEYGEN =
      images2752.budgetMoment sk .keygen BUDGET_KEYGEN := by
  rw [sub.keygenMoment_eq_direct, images2752.keygenMoment_eq_direct]
  rfl

private theorem key_final {u : MachineState} {p : OracleComp HashSpec PublicKey}
    {n aux : Nat} (path : Keygen.FinalPath images2752 u p n aux) :
    Keygen.FinalPath sub u p n aux := by
  induction path with
  | finish st fits out => exact .finish st fits out
  | hash st fits op mode args input one _ ih => exact .hash st fits op mode args input one ih

theorem key_local {A : Type} {d : Keygen.Plan A} {b : Keygen.Budget} {sk : SecretKey}
    (path : Keygen.Local images2752 b d sk) : Keygen.Local sub b d sk := by
  obtain ⟨t, k, w, entry, fits, tree⟩ := path
  refine ⟨t, k, w, entry, fits, tree.conseq le_rfl ?_⟩
  rintro u x c ⟨blocks, cycles, final⟩ _
  exact ⟨blocks, cycles, key_final final⟩

/-- Keep the same plan, path budgets, query table and cost proof, including fallback. -/
def keyEvidence {A : Type} (k : KeyEvidence images2752 A) : KeyEvidence sub A :=
  ⟨k.plan, k.budget, k.fits, fun sk => key_local (k.path sk), k.table, k.covers, k.cost⟩

theorem verify_cycles (bound : Nat) :
    sub.VerificationCycles bound ↔ images2752.VerificationCycles bound := Iff.rfl

theorem verify_compressions :
    sub.VerificationCompressionLimit ↔ images2752.VerificationCompressionLimit := Iff.rfl

/-- The direct verifier path in the machine evidence can be reused on every input. -/
theorem verify_path {h : Hash} {input : ShrincsGolf.Input sub.sizes .verify} {b o : Nat}
    (path : Across (images2752.image .verify) h (initialState images2752 .verify input) b o) :
    Across (sub.image .verify) h (initialState sub .verify input) b o := path

/-- Reuse the verifier's acceptance proof for the same wire, query and validity predicate.
Producing a signature that satisfies those conditions remains a signer obligation. -/
theorem verify_issued {Salt Body : Type} {w : Issued.Wire sub.sizes.signature Salt Body}
    {h : Hash} {m : Message} {pk : PublicKey} {ask : Salt → Query}
    {valid : Body → BitVec 256 → Prop}
    (path : Issued.Verify images2752 w h m pk ask valid) :
    Issued.Verify sub w h m pk ask valid := path

/-- Apply the generic assembly to the redesigned submission. In particular `m.sign_path`,
`m.issue` and the average evidence must concern the new signer. -/
theorem certificate_of_paths {A Salt Body : Type} {ordinary : ℕ}
    (k : KeyEvidence images2752 A) (m : MachineEvidence sub Salt Body ordinary)
    (a : AverageEvidence sub) (security : sub.Security) :
    Certificate sub (ordinary + 293410) :=
  Alias29.U2752.certificate_of_paths (kg := Keygen.Image2752.image) (sg := image)
    (vf := Verifier.image) Keygen.Image2752.valid.1 size_lt_limit Verifier.valid.1
    (keyEvidence k) m a security

#print axioms sub_admission
#print axioms sub_bytes
#print axioms keygen_run
#print axioms verify_run
#print axioms keygen_moment
#print axioms keyEvidence
#print axioms verify_issued
#print axioms certificate_of_paths

end Alias29.U2752.SignerLog
