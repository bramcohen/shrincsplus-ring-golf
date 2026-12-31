import Uniform2752NonceMixedRoot
import Uniform2752NonceMixedSeek
import Uniform2752NonceFocusedInput
import Uniform2752NonceStoredOperands

/-! Synthetic operands before any successful return. See NonceMixedRoot2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752 (Signer)
open _root_.Alias29.U2752.Signer.Scan (Row2)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (height)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Chain LocalSeek)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

theorem syntheticQuarter {p : P} {b : MachineState} {H : BitVec 64} {y : ℕ}
    (r : LocalSeek p y b) (tag : Chain.Header p H) (g : Hash)
    (o : Owner p) {t : Fin 6} (ht : 2 ≤ t.val) (i : Rank p t) :
    AtRank g (Ordered.canonical p) o t i (quarterAtRank b H o ht i) := by
  let c := (cell o ht i).1
  have bound : c.val < 4*(height p).count := by
    have h : c.val < 4*Physical.owners p := c.isLt
    rw [numOwners] at h
    exact h
  let a := Signer.MenuMiss.row o.val ((t.val-2)/2) ((t.val-2)%2)
  have L : a = Row2.dst .labels (2*c.val) := (quarterAddresses o.val t.val).1
  have R : a+32 = Row2.dst .labels (2*c.val+1) := (quarterAddresses o.val t.val).2
  have l : (quarterAtRank b H o ht i).left = Signer.MenuChain.zero := by
    change Signer.MenuChain.load b a = _
    rw [L,r.zeros (2*c.val) (by omega)]
  have u : (quarterAtRank b H o ht i).right = Signer.MenuChain.zero := by
    change Signer.MenuChain.load b (a+32) = _
    rw [R,r.zeros (2*c.val+1) (by omega)]
  exact quarterRank ht tag (by rw [u]; decide) (by rw [l]; rfl) (by rw [u]; rfl)

#print axioms syntheticQuarter
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
