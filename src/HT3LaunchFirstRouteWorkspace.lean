import HT3RouteMarksFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

From the first signer state, the 64 route execution with its caller workspace and unchanged pads. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Signer.Scan.PathWire (SamePads)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem First.route_workspace {sk : SecretKey} {h : Hash} {w : MachineState}
    (first : First sk h w) :
    ∃ v x z y k i j n, Runs .sign h w y (1267+k+i) (3178+k+j) (13+n) ∧ k ≤ 30 ∧
      Route .sign h w v x z y i j n ∧ Root.Workspace w y ∧ SamePads w y := by
  obtain ⟨v, x, z, y, k, i, j, n, run, hk, _, route⟩ := Loaded.route64 first
  have frame := (route.callerFrames first).2.2.2
  exact ⟨v, x, z, y, k, i, j, n, run, hk, route,
    ⟨(route.control first).stack, frame.startup⟩, frame.pads⟩

#print axioms First.route_workspace
end Alias29.U2752.HT3.Launch.Group
