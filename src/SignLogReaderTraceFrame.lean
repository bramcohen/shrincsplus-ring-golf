import SignLogReaderTrace2752

/-! Statement and proofs; built by the lead before landing.

A trace over bounded indices carries over to any memory that agrees on the
three limbs of every field. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
set_option autoImplicit false
set_option maxRecDepth 12000

theorem Trace.frame {xs : List (Nat × Nat)} {m u : Memory} (tr : Trace xs m)
    (bounded : ∀ a ∈ xs, a.1 < 180)
    (same : ∀ k < 180, ∀ j < 3, u (addr k + BitVec.ofNat 64 (8*j)) =
      m (addr k + BitVec.ofNat 64 (8*j))) : Trace xs u := by
  cases tr with
  | start _ => exact Trace.start u
  | step tail post other =>
    rename_i i v
    have lt : i < 180 := bounded _ List.mem_cons_self
    have h0 : u (addr i) = m (addr i) := by simpa using same i lt 0 (by decide)
    have h1 : u (addr i + 8) = m (addr i + 8) := same i lt 1 (by decide)
    have h2 : u (addr i + 16) = m (addr i + 16) := same i lt 2 (by decide)
    refine Trace.step tail ?_ (fun k hk ne j hj => (same k hk j hj).trans (other k hk ne j hj))
    rw [← post, triple, triple, h0, h1, h2]

#print axioms Trace.frame
end Alias29.U2752.SignerLog.Reader
