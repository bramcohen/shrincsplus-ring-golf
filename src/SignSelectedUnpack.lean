import SignSelectedProfile
import VerifierLoadedPath2752

/-! Statement and proofs; built by the lead before landing.

A place selected on the verifier's digest of the issued bytes gives the typed successful parse the
verifier loader needs. The signer's profile of the place is the verifier's descriptor index of the
digest, so the signature of the signer is carried over to the type indexed by the digest, the packed
bytes unpack to it, and the loader reaches the first HT0 draw with its original execution and cost
bounds. The signature stays identifiable by `HEq`. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Mark Place Accepted good)
open Descriptors (profileIndex)
set_option autoImplicit false

theorem unpack_transport {k k' : Fin 4} (e : k = k') (sig : Wire.Sig2752 k)
    (b : ShrincsGolf.Bytes 2752) (hb : b = Wire.pack sig) :
    ∃ w : Wire.Sig2752 k', Wire.unpack k' b = some w ∧ HEq w sig := by
  subst e
  refine ⟨sig, ?_, HEq.rfl⟩
  rw [hb]
  exact Wire.unpack_pack sig

theorem selected_unpack {mark : Mark} {fs : Uniform2752.Loop.History Place} {p : Place}
    (h : Hash) (input : ShrincsGolf.Input size .verify)
    (hsel : Uniform2752.Digest.select mark fs (Locate.answer h input) = some p)
    (sig : Wire.Sig2752 (Signer.Scan.PathWire.profile p)) (hin : input.2.2 = Wire.pack sig) :
    ∃ g : good (Locate.answer h input),
      ∃ w : Wire.Sig2752 (profileIndex ⟨Locate.answer h input, g⟩),
        Wire.unpack (profileIndex ⟨Locate.answer h input, g⟩)
          input.2.2 = some w ∧ HEq w sig := by
  obtain ⟨g, e⟩ := Signer.Scan.PathWire.profile_select hsel
  obtain ⟨w, hw, hh⟩ := unpack_transport e sig input.2.2 hin
  exact ⟨g, w, hw, hh⟩

theorem selected_draw {mark : Mark} {fs : Uniform2752.Loop.History Place} {p : Place}
    (kg sg : Image) (h : Hash) (input : ShrincsGolf.Input size .verify)
    (hsel : Uniform2752.Digest.select mark fs (Locate.answer h input) = some p)
    (sig : Wire.Sig2752 (Signer.Scan.PathWire.profile p)) (hin : input.2.2 = Wire.pack sig) :
    ∃ g : good (Locate.answer h input),
      ∃ w : Wire.Sig2752 (profileIndex ⟨Locate.answer h input, g⟩),
        HEq w sig ∧
        ∃ t i c, AtDraw
            (initialState (submission kg sg image) .verify input) t input
            ⟨Locate.answer h input, g⟩ w h ∧
          i ≤ maxSteps
            (profileIndex ⟨Locate.answer h input, g⟩) ∧
          c ≤ maxOrdinary
            (profileIndex ⟨Locate.answer h input, g⟩) ∧
          Unary.Run h (initialState (submission kg sg image) .verify input) t i c
            (blocks
              (profileIndex ⟨Locate.answer h input, g⟩)) := by
  obtain ⟨g, w, hw, hh⟩ := selected_unpack h input hsel sig hin
  exact ⟨g, w, hh, from_loader kg sg input h g w hw⟩

#print axioms unpack_transport
#print axioms selected_unpack
#print axioms selected_draw
end Alias29.U2752.Verifier.LoadedPath
