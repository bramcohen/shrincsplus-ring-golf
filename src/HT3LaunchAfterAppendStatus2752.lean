import HT3LaunchAfterAppendCalls
import Uniform2754StatusPathCore

/-! The two calls after the frame-64 decision, on the status path. -/

namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
open Uniform2754.StatusPath (CleanRuns)
open Uniform2754.StatusPath.Mark (Off)
open Uniform2754.Compiler (addr_of_one)
open Uniform2754.Compiler.Tape.Outer.Joint.Services.StatusClasses (header_outside)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {i k : Nat}

theorem afterAppend_off (q : Query) (one : q.blocks = 1)
    (tag : q.2.toNat % 4096 = 256 ∨ q.2.toNat % 4096 = 512) : Off q := by
  apply header_outside
  rw [(addr_of_one one).2]
  rcases tag with tip | pair
  · exact .inr (.inr (.inl tip))
  · exact .inr (.inr (.inr (.inr (.inl pair))))

/-- On either exit, a clean continuation after both packets gives a
clean run from the decision at z, with the original instruction count.
PathAll unfolds to the construct predicate used by AfterAppend.clean. -/
theorem AfterAppend.cleanRuns (b : AfterAppend m h s x z t w i k)
    (r : Loaded m h seed ra sp s) : CleanRuns m.image h Off z w k :=
  b.clean r Off afterAppend_off

/-- Locate the clean segment on the actual keygen execution. The
380737-block prefix is a run, with no cleanliness assumption or
distinctness conclusion about its queries. -/
theorem keygen_clean_after_append64 (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ z w p c k, Runs .keygen h s z p c 380737 ∧
      Runs .keygen h s w (p+k) (c+(k+294)) 380739 ∧ p+k ≤ CYCLE_LIMIT ∧
      CleanRuns Keygen.Image2752.image h Off z w k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,run,_,_,bound,_,r,front,a⟩ := keygen_after_append64 sg vf sk h
  exact ⟨_,_,_,_,_,front,run,bound.trans (by decide),a.cleanRuns r⟩

#print axioms keygen_clean_after_append64
#print axioms afterAppend_off
#print axioms AfterAppend.cleanRuns
end Alias29.U2752.HT3.Launch.Group
