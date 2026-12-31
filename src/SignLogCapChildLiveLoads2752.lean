import SignLogCapChildSharedEntry2752

/-! See docs/reduction/SignLogCapChildLiveLoads2752.md. -/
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



open Alias29.Shortage (Ans)
open Uniform2752.GiveUp.LogRows (R place Header drawSplit digit upperDigits Reached extend_out outside)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom number model)
open Alias29.U2752.SignerLog.Scan.TargetStages (ownerState ownerHash S OwnerReturn)
open Uniform2752.Asked (projected restrict_eval)
open scoped Classical
variable {D : Finset Query} {u : D → Ans}

open Uniform2752.GiveUp.LogRows (header)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel renaming Inputs → OwnerInputs

theorem OwnerBoot.liveLoads {tree : MachineState}
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (before : OwnerBoot sk m (Alias29.Contest.extend D ∅ u) pair tree)
    (top : evalWithAnswerFn (Alias29.Contest.extend D ∅ u) (root scanFull sk) = some pair)
    (pick : Uniform2752.Digest.pick (Signer.TopTokens.mark pair) a = some p)
    (choices : Signer.OwnerMenu.Choices
      (evalWithAnswerFn (Alias29.Contest.extend D ∅ u) (LogCap.bothRun sk m)).1)
    (reach : Uniform2752.GiveUp.LogRows.Reached 0 p (S sk m sa a) (Alias29.Contest.extend D ∅ u))
    (back : OwnerReturn sk m sa a (Alias29.Contest.extend D ∅ u) p) :
    let hdr := header (D := D) (p := p) (i := 0) (fun _ => one _ rfl)
    ∃ (base : OwnerInputs) (c : Fin (newCT 0)), ∀ bank : OwnerInputs,
      (∀ j : Fin 256, j.val < 4*(height p).count → bank j = base j) →
      let ft := FixedTree.fixed (height p) bank (Atom.cell hdr one)
      ∀ v : R D 0 p → Ans,
        let z := ((drawSplit hdr.draw).equiv v).1
        let raw := Alias29.Contest.extend D ∅ ((place (R D 0 p)).install u v)
        let f := ownerHash p raw
        (ft.rootOf z).Good 0 → ¬ ft.ovfOf z →
        Prepared f c (answer f p 0) ((ft.rootOf z).order 0)
          (ownerState sk m sa a (Alias29.Contest.extend D ∅ u) p raw) := by
  intro hdr
  let c := referenceCarry reach back
  obtain ⟨base,all⟩ := before.sharedOwner top pick choices sa c
    (ownerHash p (Alias29.Contest.extend D ∅ u))
  refine ⟨base,c,?_⟩
  intro bank same ft v z raw f good ok
  obtain ⟨t,entry,ring,got⟩ := all f (RingRows.RecordBound.Shared.installed p u v)
  have loaded : NamedCalls.AtLoad (height p) t bank :=
    fun j hj => (same j hj).trans (got j hj)
  have sel := before.selectors top entry
  have agree := NamedCalls.installedCells hdr one u v
  have ready := entry.ofNamed (e := Atom.cell hdr one) (z := z) ring sel loaded agree good ok
  unfold ownerState raw
  rw [launchInstalled]
  exact ready

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
