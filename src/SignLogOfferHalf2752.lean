import SignLogOfferDecode2752
import SignUpperCallback
import StepsVerificationPaths

/-! See docs/reduction/SignLogOfferDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {l : OfferUpper.Level} {j v r : Nat} (z : Layer)

open UpperDecode
open OfferUpper (Level)
open OfferZero (Kept pair bucket)
open DrawResidual (words)
open Uniform2752.CountScreen (newNX)
open Finset

theorem halves_run : Halves z := by
  intro base width hb s n sum rank out ws tail hn pos hs valid small low high aligned h pc r p dst len ret
  have place : CodeAt (slice 0x20b0 HalfDecode.code) 0x20b0 HalfDecode.code :=
    slice_at (by decide) (by decide) (by decide)
  obtain ⟨t,steps,rest⟩ := HalfUpper.run_at place base width hb s n sum rank out ws tail hn pos
    hs valid small low high aligned h pc r p dst len ret
  have here : CodeAt SignerLog.image 0x20b0 HalfDecode.code :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  exact ⟨t,_,_,fromSlice z here (by
    intro w stopped
    rcases stopped with e|e|e <;> rw [e] <;> cases z <;> decide) steps,le_rfl,rest⟩

#print axioms halves_run
end Alias29.U2752.SignerLog.Scan.OfferPath
