import SignLogCapScan2752
import SignLogRingTwinSearch2752

/-! Pair a paid physical request with its normalized one-step owner
entry, retaining the actual first seeks. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Stores.RingMeta (SameInputs)
open Attached.Route (Ring)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {entry tree old t d s : MachineState} {p : Place} {n k i j : ℕ}
  {mark : Mark} {h : Hash} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}

theorem paid_search {sk : SecretKey} {m : Message}
    (top : OwnerStartup sk m h)
    (live : LogCap.ScanAt (LogCap.tailEntry sk m) tree h mark fs i j old)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (salt : SaltWords sa s) :
    let z := ownerStart (evalWithAnswerFn h (startup sk m)) sa a p (readTarget s)
    Prefix image h ownerStop z (z.setPC 0x69cc) 1 ∧
      ∃ u v, ComparedSearch h p a sa s (z.setPC 0x69cc) u v := by
  intro z
  have high : Stores.Menu.High (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m)) := top.high
  have init : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [init] at high
  obtain ⟨jump,primed⟩ := top.primed sa (readTarget s) pick
  obtain ⟨eq,guard⟩ := paid_inputs_guard (sk,m) live init paid run ring high pick sa (readTarget s)
  have legal := legal_left eq guard (legal_owner (sk,m) high pick sa (readTarget s))
  have other : Seeded (LogCap.tailEntry sk m) z :=
    owner_seed top.seed sa a p (readTarget s)
  have same : SameInputs s (z.setPC 0x69cc) :=
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩
  exact ⟨jump,compared_search ring primed same (base_of_ring ring eq pick rfl) guard
    legal salt live.carry.seed (fun q hq => other q hq) h⟩

#print axioms paid_search
end Alias29.U2752.SignerLog.Scan.TargetStages
