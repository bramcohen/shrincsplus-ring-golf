import SignLogRingReadDescent2752
import SignLogRingReadBits2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

variable {x : Paid} {d w z s i a b u t : MachineState} {y : ℕ}

def Recorded (x : Paid) (a : MachineState) : Prop :=
  ∃ d w y u z b, Front x d w y u z a b ∧ Launch x d w ∧
    ∀ {d₀ w₀ z₀ s i : MachineState} (r : Retained x d₀ w₀ z₀ s i), KeptCopy a s →
    ∃ L, Before x.h r.a r.wire 1 L ∧
      ∀ m, m < 8 * 2^Forward.depth r.a → ordinaryNode a (Row2.dst .labels m) = L m

theorem Recorded.rows (saved : Recorded x a)
    (log : ∃ d w y u z b, Front x d w y u z a b ∧ Launch x d w ∧ StoredLog x.h x.p z a) :
    OrdinaryRows x a := by
  refine ⟨log,?_⟩
  intro d₀ w₀ z₀ s i b₀ u₀ d₁ w₁ z₁ y₀ r _ copy
  obtain ⟨d,w,y,u,z,b,f,launch,rows⟩ := saved
  obtain ⟨L,path,data⟩ := rows r copy
  refine ⟨?_,r.menuDegrees f launch,r.rowSeed,r.rowHeader f,r.menuTurns f launch copy⟩
  dsimp only
  rw [r.rowSeed,copied (A := r.a) (v := L) data]
  exact path (by decide)

#print axioms Recorded.rows
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
