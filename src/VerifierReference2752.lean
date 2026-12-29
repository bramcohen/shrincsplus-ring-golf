import VerifierReferenceLayers

/-! The 2,752-byte verifier as a computation on the public inputs and
one fixed HASH. No machine state is an argument to the reference. -/
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- Return the root computed by the verifier, or none on early rejection.
A computed root still has to equal the input key. -/
def compute (h : Hash) (input : ShrincsGolf.Input size .verify) : Option PublicKey :=
  if g : good (Locate.answer h input) then
    let a : Accepted := ⟨Locate.answer h input,g⟩
    (Wire.unpack (profileIndex a) input.2.2).bind fun w => candidate h a w input.2.1
  else none

private theorem parsed (h : Hash) (input : ShrincsGolf.Input size .verify)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    ∀ w : Wire.Sig2752 (profileIndex a), Wire.unpack _ input.2.2 = some w →
      compute h input = candidate h a w input.2.1 := by
  intro a w eq
  unfold compute
  rw [dif_pos g]
  change (Wire.unpack (profileIndex a) input.2.2).bind _ = _
  rw [eq,Option.bind_some]

theorem finished (kg sg : Image) (h : Hash) (input : ShrincsGolf.Input size .verify) :
    let z := initialState (submission kg sg image) .verify input
    Finishes h z input.2.1 (compute h input) 2257 := by
  intro z
  by_cases bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none
  · obtain ⟨t,i,j,_,status,_,_,run⟩ := LoadedPath.halt kg sg input h bad
    have missing : compute h input = none := by
      unfold compute
      split
      · rename_i g
        dsimp only
        rw [bad g]
        rfl
      · rfl
    rw [missing]
    exact failure status run
  · obtain ⟨g,unpacked⟩ := not_forall.mp bad
    obtain ⟨w,ok⟩ := Option.ne_none_iff_exists'.mp unpacked
    obtain ⟨s,i,c,d,_,_,start⟩ := LoadedPath.from_loader kg sg input h g w ok
    have run := (from_draw d).prepend start
    rw [(LayerBudget.profiles _).1] at run
    rw [parsed h input g w ok]
    exact run

theorem execute (h : Hash) (input : ShrincsGolf.Input size .verify) :
    Agrees input.2.1 (compute h input) 2257
      (evalWithAnswerFn h (Riscv.execute image CYCLE_LIMIT
        (initialState images2752 .verify input))) :=
  (finished Keygen.Image2752.image Signer.image h input).at_cutoff
    (images2752_verify_finished h input)

private theorem unit_none (r : Option Unit) : r = none ↔ ¬ r = some () := by
  cases r <;> simp

/-- The actual contest interface returns success precisely for a
matching candidate and charges exactly 2,257 blocks in that case. -/
theorem verify (h : Hash) (input : ShrincsGolf.Input images2752.sizes .verify) :
    let r := evalWithAnswerFn h (images2752.run .verify input)
    (r.output = some () ↔ compute h input = some input.2.1) ∧
    (r.output = none ↔ compute h input ≠ some input.2.1) ∧
    (r.output = some () → r.compressions = 2257) := by
  have a := execute h input
  have ok : (evalWithAnswerFn h (images2752.run .verify input)).output =
      some () ↔ compute h input = some input.2.1 := by
    rw [← a.success]
    simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    change (if (evalWithAnswerFn h (Riscv.execute image CYCLE_LIMIT
      (initialState images2752 .verify input))).exit = .success then some () else none) =
      some () ↔ _
    split <;> simp [*]
  refine ⟨ok,?_,fun eq => ?_⟩
  · exact (unit_none _).trans (not_congr ok)
  · rw [images2752.run_compressions]
    exact a.count (ok.mp eq)

#print axioms finished
#print axioms execute
#print axioms verify
end Alias29.U2752.Verifier.Reference
