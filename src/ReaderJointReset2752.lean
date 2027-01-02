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
open Alias29.U2752.SignerLog.Scan.TargetStages (install pay paid_decode)
open Retry.A5 (LocalSeek OfferAt)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
  (normTable normFields normControl installedTarget primedContext)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.DebitReadback (credit)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (LoadsAt)
open Attached.Route (height)
open Stores.Menu (High)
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

private theorem count_frame (v : MachineState) (a : BitVec 256) (p : Place) (c : ℕ)
    (q : Word) (cell : CountCell q) :
    ((ownerStart v 0 a p c).setPC 0x69cc).getMem q = v.getMem q := by
  obtain ⟨lo, hi⟩ := cell.bounds
  simp only [ownerStart, install, MachineState.getMem_setPC, MachineState.writeWords]
  iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]
  refine (Stores.attached_frame' (t := pay v 0 a p) rfl rfl (paid_decode v 0 a p).1 q ?_).trans ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  · simp only [pay, MachineState.getMem_setPC, MachineState.getMem_setReg, MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd lo (by decide))]

private theorem zero_labels {p : Place} {b : MachineState}
    (zero : ∀ q : Word, 0x44000 ≤ q.toNat → q.toNat < 0x48000 → b.getMem q = 0)
    (i : ℕ) (hi : i < 8 * (height p).count) :
    Signer.MenuChain.load b (Row2.dst .labels i) = Signer.MenuChain.zero := by
  have cap : (height p).count ≤ 64 := by cases height p <;> decide
  have lane (k : Word) (hk : Row2.Lane k) : b.getMem (Row2.dst .labels i+k) = 0 := by
    have eq := Row2.dst_nat (m := .labels) (i := i) (by omega) hk
    change (Row2.dst .labels i+k).toNat = 0x44000 + 32*i + k.toNat at eq
    have := hk.bounds
    exact zero _ (by omega) (by omega)
  have first : b.getMem (Row2.dst .labels i) = 0 := by simpa using lane 0 (.inl rfl)
  unfold Signer.MenuChain.load Signer.MenuChain.zero
  rw [first, lane 8 (.inr (.inl rfl)), lane 16 (.inr (.inr rfl))]

theorem jointOwnerStart (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    ∃ b : MachineState, PostSeek input p c b ∧ LocalSeek p c.val b := by
  obtain ⟨v, boot, counted⟩ := fixedBootWithCounts input
  obtain ⟨a, pick⟩ := dummyPick p
  obtain ⟨x, cut⟩ := boot.clear 0 c.val pick
  let S := (ownerStart v 0 a p c.val).setPC 0x69cc
  have init : Primed p a 0 S := (boot.primed 0 c.val pick).1
  obtain ⟨b, _, seek, inst, ring, empty, high, loads, _, _, fresh, headers, zero⟩ :=
    cut.seekWithHeaders init (fun _ => 0)
  have table := normTable boot.table 0 a p c.val
  have fields := normFields v 0 c.val pick
  have carry : (b.getMem 0x18f0).toNat = c.val := by
    rw [seek.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
    exact installedTarget v 0 a p c.val (c.isLt.trans (by decide))
  have pos := (normControl table fields seek).2.pos
  have countsS : allCounts (Bitmap.mem S) :=
    allCounts.preserve counted (count_frame v a p c.val)
  have countsB : allCounts (Bitmap.mem b) := by
    apply allCounts.preserve countsS
    intro q cell
    exact seek.storage q (.inl (.inl (.inl
      ⟨cell.bounds.1, by have := cell.bounds.2; omega⟩)))
  have offer : OfferAt p b := by
    constructor
    · rw [seek.ready.fields 4328 (by decide) (by decide)]
      have tag : S.getMem 4328 = BitVec.ofNat 64 p.1.val := fields.digitAt 0
      have small : p.1.val < 2 ^ 64 := p.1.isLt.trans (by decide)
      rw [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    · rw [pos, SignerLog.Keys.pos, Packets.pos]
      omega
  exact ⟨b, ⟨a, S, seek, ⟨table, fields, init, inst, choicesOfEmpty empty, ring _⟩,
    carry, pos, loads, high, (credit inst).ge, primedContext init seek (ring _)⟩,
    ⟨⟨S, seek⟩, offer, carry, fresh, countsB, headers, zero_labels (p := p) zero⟩⟩

theorem jointIsolatedStart (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    ∃ b : MachineState, PostSeek input p c b := by
  obtain ⟨b, post, _⟩ := jointOwnerStart input p c
  exact ⟨b, post⟩

/-- The focused and ordered paths use this common post-seek state. -/
def focusedEntry (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) : MachineState :=
  Classical.choose (jointOwnerStart input p c)

theorem focusedEntry_spec (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    PostSeek input p c (focusedEntry input p c) :=
  (Classical.choose_spec (jointOwnerStart input p c)).1

theorem focusedEntry_local (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (c : Fin (newCT 0)) :
    LocalSeek p c.val (focusedEntry input p c) :=
  (Classical.choose_spec (jointOwnerStart input p c)).2

#print axioms jointOwnerStart
#print axioms focusedEntry_local
#print axioms jointIsolatedStart
#print axioms focusedEntry
#print axioms focusedEntry_spec
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
end
