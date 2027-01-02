import R9aCounts2752
import SignLogA5Startup2752
import SignLogRingLegal2752

/-! See R9aRanges2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner.LogRows (alike paired heads_zero)
open Retry.A5 (FreshCounters seekQuiet)
open Issue (Prefix ownerStop)
open RingRows.Twin.Cross (toClear)
attribute [local irreducible] RingRows.price
variable {s t u v : MachineState} {p : Place} {a b : BitVec 256}
    {sa sb : Salt} {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}

open Retry.A5
open Alias29.U2752.LogCap (HasCounts)
open Alias29.Images.FieldTree (Node)
variable {f : Hash} {w : MachineState} {y : ℕ}

open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows.Twin.Cross (Admissible)

theorem launchBank {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree) :
    nextBank .ht0 (evalWithAnswerFn h (launch sk m)) := by
  obtain ⟨frame,room,safe,span⟩ := boot.boot
  have front := (frame.front room safe span root).2
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  rw [front.launch_eq.1,start]
  have banks := LogCap.BootProof.banksAtBoot frame.pc
  refine highFrame.next ?_ banks.2
  intro q hq
  exact LogCap.first_mem _ q (by omega)

theorem enteredHigh (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place) (y : ℕ) :
    highFrame v (entered v sa a p y) := by
  intro q hq
  change (ownerStart v sa a p y).getMem q = _
  rw [ownerStart,install_above _ _ _ _ q (by omega),decode_above _ _ _ _ q (by omega)]

theorem admissibleAt (top : OwnerStartup sk m h) (sa : Salt) (y : ℕ)
    (pickA : pick mark a = some p) :
    Admissible (height p).value.toNat
      (entered (evalWithAnswerFn h (startup sk m)) sa a p y) := by
  let v := evalWithAnswerFn h (startup sk m)
  have high : Stores.Menu.High (LogCap.tailEntry sk m) v := top.high
  have eq : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [eq] at high
  refine ⟨legal_owner (sk,m) high pickA sa y,?_⟩
  have before : FieldConstants (pay v sa a p) :=
    ((FieldConstants.initial (sk,m)).keep high).keep fun q hq => pay_above v sa a p q (by omega)
  change ((ownerStart v sa a p y).getByte (Stores.RingMeta.digitAt 45)).toNat ≤ 13
  rw [MachineState.getByte,ownerStart,install_low _ _ _ _ _ (by decide)]
  exact RingDigits.decoder45 rfl before

structure Openable (p : Place) (a : BitVec 256) (sa : Salt) (s : MachineState) : Prop where
  ready : Prepared p a sa s
  fields : RingFields (PathWire.profile p) s
  bank : nextBank .ht0 s

theorem BothSeeks.openable (run : BothSeeks f v p y sa sb a b u w)
    (bank : nextBank .ht0 v)
    (l : Admissible (height p).value.toNat (entered v sa a p y))
    (r : Admissible (height p).value.toNat (entered v sb b p y)) :
    Openable p a sa u ∧ Openable p b sb w :=
  ⟨⟨run.pair.fstReady,run.pair.leftFields l _,
     run.pair.leftHigh.next ((enteredHigh v sa a p y).next bank)⟩,
   ⟨run.pair.sndReady,run.pair.rightFields r _,
     run.pair.rightHigh.next ((enteredHigh v sb b p y).next bank)⟩⟩

theorem Openable.move (ready : Openable p a sa s) (low : Attached.Route.OwnerInputs s t)
    (high : highFrame s t) : Openable p a sa t := by
  refine ⟨ready.ready.move low,?_,high.next ready.bank⟩
  intro i hi
  rw [low.triple i (by omega)]
  exact ready.fields i hi

#print axioms launchBank
#print axioms enteredHigh
#print axioms admissibleAt
#print axioms BothSeeks.openable
#print axioms Openable.move
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
