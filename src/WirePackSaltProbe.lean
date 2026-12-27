import VerifierPositionLoaded

/-! Kernel probes for the first HASH of the verifier, one declaration each. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem t0 (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = answer h input := rfl

theorem t1 (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := rfl

theorem t2 (h : Hash) (input : ShrincsGolf.Input size .verify) :
    answer h input = h (msg (SaltReader.salt input.2.2 0 64 64 28) input.1) := by
  unfold answer
  rfl

theorem t3 (h : Hash) (input : ShrincsGolf.Input size .verify) :
    (fun c : Contest.SaltWire.Salt => h (msg c input.1)) =
      (fun c : Contest.SaltWire.Salt => h (msg c input.1)) := rfl

theorem t4 (h : Hash) (input : ShrincsGolf.Input size .verify) (c : Contest.SaltWire.Salt) :
    h (msg c input.1) = h (msg c input.1) := rfl

end Alias29.U2752.Verifier.Locate
