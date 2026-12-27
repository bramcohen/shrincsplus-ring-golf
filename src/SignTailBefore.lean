import SignTailSelectedDraw
import VerifierPlainLoader
import VerifierBudgetFrames

/-! Statement and proofs; built by the lead before landing.

From a place selected on the indexed answer of the attached entry, the verifier loader reaches the
first HT0 draw with its bounds, and at that draw the exact ordered draw entry on the owner labels
and the layer budget `Before` the layer zero hold, with the original public key and `HEq` of the
signature. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Mark Place Accepted good)
open Descriptors (profileIndex)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem tail_before {mark : Mark} {fs : Uniform2752.Loop.History Place} {p : Place}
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
              (profileIndex ⟨Locate.answer h input, g⟩)) ∧
          DrawEntry.Entry t ⟨Locate.answer h input, g⟩ 0 (labels ⟨Locate.answer h input, g⟩ w h) ∧
          LayerBudget.Before (initialState (submission kg sg image) .verify input) input.2.1
            ⟨Locate.answer h input, g⟩ w 0 t := by
  obtain ⟨g, w', hw, t', i, c, d, hi, hc, run⟩ :=
    tail_selected_draw (mark := mark) (fs := fs) kg sg h sig tl w z hit input hin loaded hn hsel
  exact ⟨g, w', hw, t', i, c, d, hi, hc, run, FirstPlain.entry d, LayerBudget.start d⟩

#print axioms tail_before
end Alias29.U2752.Verifier.LoadedPath
