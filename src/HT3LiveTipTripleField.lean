import HT3LiveTipTripleExact
import HT3LiveBufferRoundtrip
import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

While seeking at a tip row whose triple word is still untouched, the triple register-relative word is the triple buffer address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u y : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem seeking_tip_triple (a : Seeking m s u w j) (ok : tipAt w j d) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    TopHash.triple u = buf j := by
  obtain ⟨base, tip, _, tr, _⟩ := ok
  exact live_tip_triple_exact a (live_tip_triple fields tip base.2.1 mem tr)
    (buf_roundtrip base.2.1)

#print axioms seeking_tip_triple
end Alias29.U2752.HT3.Launch.Group
