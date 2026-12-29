import SignLogOwnerBuffers2752
import SignLogBootSpan2752

/-! At each picked owner, recover the omitted triples and the path
padding from the actual common startup frame. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.PathWire (profile ownerRow)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem TopTravel.buffers {sk : SecretKey} {m : Message} {h : Hash}
    {mark : Mark} {n : ℕ} {a : BitVec 256} {p : Place}
    (top : TopTravel sk m h mark n) (room : n ≤ CYCLE_LIMIT)
    (sa : Salt) (target : ℕ) (pick : Uniform2752.Digest.pick mark a = some p) :
    Buffers (profile p) (ownerRow a (profile p))
      (ownerStart (evalWithAnswerFn h (startup sk m)) sa a p target) := by
  have span := (top.front_full room).2.1
  have same : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  rw [same] at span
  exact startup_buffers (sk,m) (fun x lo hi => span x (by omega) hi) sa target pick

#print axioms TopTravel.buffers
end Alias29.U2752.SignerLog.Scan.TargetStages
