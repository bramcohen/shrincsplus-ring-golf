import ReaderOwnerStart2752
import Uniform2752NonceMixedSeek

/-! Post-seek isolated owner reset (`1.1.1.8.8.4.3.2–4`): fixes one draw-independent
post-seek state `focusedEntry input p c` per `(p, c)` together with `SyntheticData`,
`SearchStart`, `Installation`, `Choices`, `RingFields`, `carry`, `pos`, `LoadsAt`,
`High`, `credit`, and `Context`.
See Carbon3ReaderRisks23.md §1.2 and §3.1 Step 2.1. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
  (normTable normFields normControl installedTarget primedContext)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.DebitReadback (credit)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (LoadsAt)
open Attached.Route (height)
open Stores.Menu (High)
open Retry.A5 (LocalSeek OfferAt)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

/-- Joint synthetic reset data tying the primed metadata source `S` to the
draw-independent post-seek state `b`. -/
structure SyntheticData (p : Place) (a : BitVec 256) (sa : Salt) (S b : MachineState) : Prop where
  table : Signer.HalfDecode.Table S
  fields : SignerLog.Scan.OfferWire.FieldsAt S p
  primed : Primed p a sa S
  inst : LogCap.OwnerStart.Installation (height p) b
  choices : Signer.OwnerMenu.Choices b
  ring : RingFields (PathWire.profile p) b

/-- Post-seek isolated entry witness for `(input, p, c)`, independent of any block draw. -/
def PostSeek (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) (b : MachineState) : Prop :=
  ∃ (a : BitVec 256) (S : MachineState),
    SearchStart (height p) S b ∧
    SyntheticData p a 0 S b ∧
    (b.getMem 0x18f0).toNat = c.val ∧
    (b.getMem 4320).toNat = SignerLog.Keys.pos p ∧
    LoadsAt b zeroInputs ∧
    High (initialState legacy2752 .sign input) b ∧
    1150000 ≤ LogCap.OwnerPass.slots b ∧
    LogCap.OwnerPass.Context p a 0 b

theorem jointIsolatedStartWithLocalSeek (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    ∃ b : MachineState, PostSeek input p c b ∧ LocalSeek p c.val b := by
  let st := starts input
  let S := (ownerStart st.base 0 (st.digest p) p c.val).setPC 0x69cc
  have init := (st.boot.primed 0 c.val (st.pick p)).1
  obtain ⟨b,_,seek,inst,ring,empty,high,loads,_,_,fresh,headers,zeros⟩ :=
    (st.cut p c).seekWithLocalFacts init (fun _ => 0)
  have table := normTable st.boot.table 0 (st.digest p) p c.val
  have fields := normFields st.base 0 c.val (st.pick p)
  have carry : (b.getMem 0x18f0).toNat = c.val := by
    rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact installedTarget st.base 0 (st.digest p) p c.val (c.isLt.trans (by decide))
  have pos := (normControl table fields seek).2.pos
  have offer : OfferAt p b := by
    constructor
    · have tag := fields.digitAt 0
      change S.getMem 4328 = BitVec.ofNat 64 p.1.val at tag
      rw [seek.ready.fields 4328 (by decide) (by decide),tag,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := p.1.isLt; omega)]
    · rw [pos]
      unfold SignerLog.Keys.pos Packets.pos
      omega
  have counts : LogCap.HasCounts b := by
    apply allCounts.preserve (normCounts st.boot.counts 0 (st.digest p) p c.val)
    intro q cell
    exact seek.storage q (.inl (.inl (.inl ⟨cell.bounds.1,by have := cell.bounds.2; omega⟩)))
  exact ⟨b,⟨st.digest p,S,seek,⟨table,fields,init,inst,choicesOfEmpty empty,ring _⟩,
    carry,pos,loads,high,(credit inst).ge,primedContext init seek (ring _)⟩,
    ⟨⟨S,seek⟩,offer,carry,fresh,counts,headers,zeros⟩⟩

theorem jointIsolatedStart (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    ∃ b : MachineState, PostSeek input p c b := by
  obtain ⟨b,post,_⟩ := jointIsolatedStartWithLocalSeek input p c
  exact ⟨b,post⟩

/-- Fixed post-seek machine state chosen once per `(input, p, c)` before any block draw. -/
def focusedEntry (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) : MachineState :=
  Classical.choose (jointIsolatedStartWithLocalSeek input p c)

theorem focusedEntry_spec (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    PostSeek input p c (focusedEntry input p c) :=
  (Classical.choose_spec (jointIsolatedStartWithLocalSeek input p c)).1

theorem focusedEntry_localSeek (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    LocalSeek p c.val (focusedEntry input p c) :=
  (Classical.choose_spec (jointIsolatedStartWithLocalSeek input p c)).2

#print axioms jointIsolatedStartWithLocalSeek
#print axioms jointIsolatedStart
#print axioms focusedEntry
#print axioms focusedEntry_localSeek
#print axioms focusedEntry_spec
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
end
