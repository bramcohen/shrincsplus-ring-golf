import SignLogA5Search2752
import SignLogTraceReplay2752

/-! Separate the reference startup from the paid search oracle. See R9aFields2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs SameRows digitAt)
open Attached.Route (Ring height FixedHead)
open RingRows.Twin (Legal Agree)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
attribute [local irreducible] RingRows.price


open Issue (Prefix ownerStop)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)

variable {entry tree old t d s : MachineState} {p : Place} {n k i j : ℕ}
  {mark : Mark} {h : Hash} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}

theorem paidFromTemplate {g : Hash} {sk : SecretKey} {m : Message}
    (top : OwnerStartup sk m g)
    (live : LogCap.ScanAt (LogCap.tailEntry sk m) tree h mark fs i j old)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (salt : SaltWords sa s) :
    let z := ownerStart (evalWithAnswerFn g (startup sk m)) sa a p (readTarget s)
    Prefix image h ownerStop z (z.setPC 0x69cc) 1 ∧
      ∃ u v, TracedSearch h p a sa s (z.setPC 0x69cc) u v := by
  intro z
  have high : Stores.Menu.High (LogCap.tailEntry sk m) (evalWithAnswerFn g (startup sk m)) := top.high
  have init : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [init] at high
  obtain ⟨_,primed⟩ := top.primed sa (readTarget s) pick
  obtain ⟨eq,guard⟩ := paid_inputs_guard (sk,m) live init paid run ring high pick sa (readTarget s)
  have legal := legal_left eq guard (legal_owner (sk,m) high pick sa (readTarget s))
  have other : Seeded (LogCap.tailEntry sk m) z :=
    owner_seed top.seed sa a p (readTarget s)
  have same : SameInputs s (z.setPC 0x69cc) :=
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩
  have digit : (s.getByte (digitAt 45)).toNat ≤ 13 := by
    let v := evalWithAnswerFn g (startup sk m)
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial (sk,m)).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    rw [← eq.digits 45 (by decide),MachineState.getByte,ownerStart,
      install_low _ _ _ _ _ (by decide)]
    exact RingDigits.decoder45 rfl before
  exact ⟨owner_jump z h rfl,tracedSearch ring primed same (base_of_ring ring eq pick rfl) guard
    legal digit salt live.carry.seed (fun q hq => other q hq) h⟩

theorem equal_seek {g : Hash} {start u v : MachineState} {len : ℕ}
    (left : good h ownerStop (.leaf p) start u len)
    (right : good g ownerStop (.leaf p) start v len)
    (same : ∀ q, permitted (.leaf p) q → h q = g q) : u = v := by
  obtain ⟨pl,qs,tl,al⟩ := left
  obtain ⟨pr,rs,tr,_⟩ := right
  obtain ⟨⟨l,_⟩,⟨r,_⟩⟩ := Issue.replay_glue pl tl pr tr
    (fun q hq _ => same q (al q hq).1)
  exact congrArg Prod.fst ((l 0).symm.trans (r 0))

#print axioms paidFromTemplate
#print axioms equal_seek
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
