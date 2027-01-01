import SignLogOwnerActiveLabels2752
import ReaderOwnerReady2752
import SignLogRetainedIssueBoot2752
import SignLogOwnerPrimed2752
import SignLogA5Startup2752

/-! See SignLogOwnerPhysical2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open LogCap.OwnerPass (Prepared)
open InstalledRows (mask response)
open Stores.Menu (High)
open Stores.RingMeta (digitAt)
open Attached.Route (height)
open RingRows.LogCharge (price_bound)
open Retry.A5 (StartupBanks BankFrame)
attribute [local irreducible] RingRows.price

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {tree : MachineState} {p : Place} {mark : Mark} {a : BitVec 256}

theorem returnedBanks (ret : LogCap.BootProof.Returned sk m h pair tree) :
    StartupBanks (evalWithAnswerFn h (startup sk m)) := by
  obtain ⟨frame,room,_⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have eq := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  rw [eq]
  apply (LogCap.BootProof.banksAtBoot frame.pc).move
  intro q lo _
  exact LogCap.first_mem _ q (by omega)

theorem actualReady (ret : LogCap.BootProof.Returned sk m h pair tree)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick mark a = some p) (sa : Salt) (c : Fin (newCT 0)) :
    ∃ L : Inputs, ∀ g : Hash, RingRows.OutsideEq (mask p h) g →
      ∀ {Q : Type} (e : Atom ↪ Q) (z : Q → Ans), ReadsAtoms p g (z ∘ e) →
      ((fixedModel (height p) L e).rootOf z).Good 0 →
      ¬ (fixedModel (height p) L e).ovfOf z →
      Alias29.U2752.LogCap.OwnerPass.Prepared g c (response p g) (((fixedModel (height p) L e).rootOf z).order 0)
        (ownerStart (evalWithAnswerFn h (startup sk m)) sa a p c.val) := by
  let v := evalWithAnswerFn h (startup sk m)
  let origin := ownerStart v sa a p c.val
  let s := origin.setPC 0x69cc
  obtain ⟨front,_,scan⟩ := ret.initialIssue top
  have tab : Signer.HalfDecode.Table v := scan.1.carry.counts.1
  obtain ⟨_,init⟩ := front.primed sa c.val pick
  have high : High (LogCap.tailEntry sk m) v := front.high
  have startEq : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [startEq] at high
  have legal : RingRows.Twin.Legal (height p).value.toNat s :=
    legal_owner (sk,m) high pick sa c.val
  have digit : (s.getByte (digitAt 45)).toNat ≤ 13 := by
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial (sk,m)).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    change (origin.getByte (digitAt 45)).toNat ≤ 13
    rw [MachineState.getByte,show origin = ownerStart v sa a p c.val from rfl,ownerStart,
      install_low _ _ _ _ _ (by decide)]
    exact RingDigits.decoder45 rfl before
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have entry : RingRows.Twin.Entry (height p).value.toNat s :=
    ⟨init.pc,init.stack,congrArg BitVec.toNat init.height,init.parameters.caps⟩
  obtain ⟨x,clear,extra,labels,log,replay⟩ := RingRows.Twin.fixedClear (mask p h)
    (p := p) (s := s) (startPosition v sa c.val pick) entry lo hi legal digit
  refine ⟨RingRows.Twin.clearInputs x,?_⟩
  intro g same Q e z read good ok
  obtain ⟨t,charge,seek,kept,frame,inst⟩ :=
    seekInstalled (s := s) (d := height p) g init.parameters clear
  obtain ⟨n,path,bound⟩ := ((replay g same).trans charge).prefixRun
  have pre := (owner_jump origin g rfl).trans path
  have price := price_bound lo hi
  have cost : 1+n ≤ 33688580 := by omega
  have full := extra.trans frame
  have above : ∀ q : Word, 0x800000 ≤ q.toNat → t.getMem q = v.getMem q := by
    intro q lower
    exact (full q (.inr (.inr lower))).trans
      ((install_above _ _ _ _ q (by omega)).trans (decode_above v sa a p q (by omega)))
  have banks : BankFrame v t := fun q lower _ => above q lower
  have choices : Signer.OwnerMenu.Choices t := ((returnedBanks ret).move banks).2.choices
  have finalHigh : High (initialState legacy2752 .sign (sk,m)) t :=
    fun q lower => (above q (by omega)).trans (high q lower)
  have ring : RingFields (PathWire.profile p) t := by
    intro i hi'
    rw [kept.inputs.triple i (by omega)]
    exact labels _ i hi'
  have fields := (Stores.Owner.LogRows.Installed.normControl
    (Stores.Owner.LogRows.Installed.normTable tab sa a p c.val)
    (Stores.Owner.LogRows.Installed.normFields v sa c.val pick) seek).2
  have access : Access p g t (RingRows.Twin.clearInputs x) e z (height p) :=
    ⟨read,fields.pos,RingRows.Twin.activeLabels (H := height p) log entry.caps kept,
      ⟨(sk,m),finalHigh⟩⟩
  obtain ⟨A,eq,yes,no⟩ := access.root good ok
  rw [← eq]
  exact Stores.Owner.LogRows.Installed.normalizedPrepared (veto := c) tab pick init seek inst
    A yes no choices ring pre (Stores.Owner.LogRows.Installed.normReserve _ cost)

#print axioms returnedBanks
#print axioms actualReady
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
end
