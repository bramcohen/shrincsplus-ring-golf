import SignTailAnswer
import SignSelectedUnpack

/-! Statement and proofs; built by the lead before landing.

The signer's indexed answer is the answer of the verifier, so a place selected on the indexed
answer of the stream of the attached entry is selected on the verifier's digest of the issued
bytes. The verifier loader then reaches the first HT0 draw with its original bounds and the
signature stays identifiable by `HEq`. The selection of the place stays an explicit hypothesis on
the indexed answer. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Mark Place Accepted good)
open Descriptors (profileIndex)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem tail_selected_draw {mark : Mark} {fs : Uniform2752.Loop.History Place} {p : Place}
    {a : BitVec 256} {old d s t v : MachineState}
    {f : Signer.Scan.Attached.Route.Records p a old d s} {cost : Nat}
    (kg sg : Image) (h : Hash)
    (sig : Wire.Sig2752 (Signer.Scan.PathWire.profile p))
    (tl : Signer.Scan.Attached.Route.Records.Tail f h t sig v cost)
    (w : Signer.Scan.Attached.Route.HeadTrail f.prior)
    (z : Signer.Scan.Attached.Route.HeadTrail.Blank d)
    {entry : MachineState} {n b : Nat}
    (hit : Signer.Scan.AttachedEntry entry h old d n b a p)
    (input : ShrincsGolf.Input size .verify) (hin : input.2.2 = Wire.pack sig)
    (loaded : Uniform2752.Loop.Loaded entry input.1) (hn : n < 2^25)
    (hsel : Uniform2752.Digest.select mark fs
      (h (Alias29.Contest.SaltWire.index entry h (2^25 - (n+1)))) = some p) :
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
  have ans := Signer.Scan.Attached.Route.HeadTrail.answer_indexed tl w z hit input hin loaded hn
  have hsel' : Uniform2752.Digest.select mark fs (Locate.answer h input) = some p := by
    rw [ans]
    exact hsel
  exact selected_draw kg sg h input hsel' sig hin

#print axioms tail_selected_draw
end Alias29.U2752.Verifier.LoadedPath
