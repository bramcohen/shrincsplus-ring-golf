import SignLogCapChildPairImage2752
import SignLogCapChildRingOwner2752
/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogCap.OwnerStart (Installation)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (initial room)
open Alias29.U2752.SignerLog.Scan.OfferWire (answer FieldsAt)
open Alias29.U2752.SignerLog.Scan.TargetStages
  (SearchStart Primed ownerStart readTarget RingFields)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open Attached.Route (height)
open Alias29.Images.FieldTree renaming Node → TopNode
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (startup launch owner_startup)
open OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (common)
open Uniform2752.Asked (calls)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {boot s t : MachineState} {mark : Mark} {g : Hash}
  {p : Place} {veto : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {n : Nat}

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : TopNode × TopNode}


open Alias29.U2752.SignerLog.Scan (legacy_initial)
open Alias29.U2752.SignerLog.Scan.TargetStages (legalBounded)


open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages (install_above decode_above)

def Selectors (t : MachineState) := ∀ n, n < 616 → ∀ b, b < 2 →
  selectByte t n b = PairOrder.coord n b

theorem OwnerBoot.selectors {tree : MachineState} (before : OwnerBoot sk m h pair tree)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (entry : OwnerEntry g p sa a veto
      (ownerStart (evalWithAnswerFn h (launch sk m)) sa a p veto.val) t) :
    Selectors t := by
  obtain ⟨frame,budget,safe,span⟩ := before
  have start := (frame.front budget safe span top).2
  have high := (owner_startup frame budget span).high
  have same : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [same] at high
  have keep : Menu.High (initialState legacy2752 .sign (sk,m)) t := by
    intro x hx
    rw [entry.search.storage x (.inl (.inl (.inr (.inr hx)))),MachineState.getMem_setPC,
      start.launch_eq.1,ownerStart,install_above _ _ _ _ x (by omega),
      decode_above _ _ _ _ x (by omega),high x hx]
  intro n hn b hb
  rw [← PairOrder.initialCoord (sk,m) hn hb,selectByte,selectByte,
    MachineState.getByte,MachineState.getByte,keep]
  rw [alignToDword_toNat,Signer.OwnerTip.w,bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Selectors.nonce (sel : Selectors t) {k b : Nat} (hk : k < 25) (hb : b < 2) :
    Signer.MenuMiss.nonce t k b = PairOrder.coord k b := by
  rw [← sel k (by omega) b hb,Signer.MenuMiss.nonce,Signer.MenuMiss.table,
    selectByte,Signer.MenuMiss.w,Signer.MenuMiss.w,← BitVec.ofNat_add]

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
