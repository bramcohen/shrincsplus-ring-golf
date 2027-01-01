import SignLogOwnerIsolated2752
import SignLogOwnerSaltFixed2752

/-! Physical branch of O5. See SignLogSelectedWitness2752, first section.
Keep the chosen head and all the actual path words until after verification. -/
namespace Alias29.U2752.Signer.Scan.PathWire.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.SignerLog.Scan.TargetStages (SaltWords physical_salt)
open Stores.OwnerOffer (Pair regs query)
open Stores.OwnerOffer.Callback (Done)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s y : MachineState} {k : Fin 4} {r : ℕ} {sa : Salt} {h : Hash}

/-- The existential part of CapIssue.TypedSig with its profile and signature fixed. -/
def TypedAt (y : MachineState) (k : Fin 4) (w : Wire.Sig2752 k) : Prop :=
  ∃ (l : OwnerPath.Height) (row n : ℕ) (ps : Lower.Pairs),
    OwnerCodec.Returned l row n ps y ∧ n + OwnerPath.height l = 36 ∧
    Reveal.Opening.Ready (OwnerCodec.tip row ps y) ∧ y.getMem 0x1900 = HT3.word k.val ∧
    OwnerCodec.fields l row ps y = Wire.fields w

theorem words_of_value (eq : (PackValue.triple y.mem 0).toNat = sa.val) : SaltWords sa y := by
  change (y.getMem 0x70010 ++ (y.getMem 0x70008 ++ y.getMem 0x70000)).toNat = _ at eq
  rw [BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (y.getMem 0x70008 ++ y.getMem 0x70000).isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (y.getMem 0x70000).isLt,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq] at eq
  have low := (y.getMem 0x70000).isLt
  have mid := (y.getMem 0x70008).isLt
  have small := ZMod.val_lt sa
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_ofNat]
    omega
  · change _ = 0
    omega

def Tail (k : Fin 4) (r : ℕ) (ps : Lower.Pairs) (y : MachineState) (path : OwnerCodec.Path k) :=
  ∀ i : Fin 36, (OwnerCodec.pathField (owner k) r ps y (144+i.val)).toNat = (path i).val

theorem stored {ps : Lower.Pairs} {head : OwnerCodec.Head}
    (entry : OwnerCodec.Returned (owner k) r (ownerStart k) ps y)
    (prior : Stored k y) (small : Siblings k r ps y)
    (z : ZeroPads y) (ready : Reveal.Opening.Ready (OwnerCodec.tip r ps y))
    (prof : y.getMem 0x1900 = HT3.word k.val) (common : head.agrees r ps y) :
    ∃ path : OwnerCodec.Path k, TypedAt y k (head.attach path) ∧ Tail k r ps y path := by
  obtain ⟨u,_,_,_,_,_,out⟩ := entry.opening
  have pads : ZeroPads u := by
    intro i
    have room : ownerStart k + OwnerPath.height (owner k) ≤ 38 := by rw [total]; decide
    exact (OwnerCodec.pad (i := 144+i.val) out room (by omega)).trans (z i)
  choose path eq using stored_slot out prior small
  have tail : Tail k r ps y path := by
    intro i
    rw [← OwnerCodec.afterPath out (total _) (by omega)]
    exact triple pads (eq i) (lt_of_lt_of_le (path i).isLt (field_size _ _))
  exact ⟨path,⟨_,_,_,_,entry,total _,ready,prof,OwnerCodec.Head.join common tail⟩,tail⟩

/-- Physical producer facts at the offer that returned one. -/
structure Offer (s y : MachineState) (k : Fin 4) (r : ℕ) (h : Hash) (sa : Salt) : Prop where
  saved : SavedSlots k r s
  header : Header s
  done : Done (OwnerFinish.tree (owner k)) s y (h (query s))
  hit : y.getReg .x10 = 1
  pair : Pair (regs s)
  links : Linked k r s
  menu : MenuLinks (OwnerCodec.tip r (observed k r s) s)
  small : Siblings k r (observed k r s) s
  ok : OwnerFinish.Ranges (OwnerFinish.input r (observed k r s) s (h (query s)))
  lo : s.getMem 0x70000 = BitVec.ofNat 64 sa.val
  hi : s.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64)

theorem witness (f : Offer s y k r h sa) :
    ∃ path : OwnerCodec.Path k,
      TypedAt y k (f.ok.head.attach path) ∧ SaltWords sa y ∧
      f.ok.head.salt.val = sa.val ∧ Tail k r (observed k r s) y path := by
  obtain ⟨hit,good⟩ := f.done.selected_iff.mp f.hit
  have back := OwnerFinish.returned f.done hit good (f.saved.route f.header f.pair f.links)
  obtain ⟨valid,sep⟩ := f.menu.opening f.header f.links f.pair
  have drawn := (OwnerFinish.selected f.done hit good).2
  have ready := OwnerFinish.ready f.done drawn valid
  have common := OwnerFinish.head_agrees f.done drawn valid sep f.ok.winning
  have values : Siblings k r (observed k r s) y := by
    intro q hq
    rw [ownerNode_callback f.done back.trail (f.links.separated f.pair) q]
    exact f.small q hq
  obtain ⟨path,typed,tail⟩ := stored back (f.saved.slots.move f.done.path_span) values
    (f.done.path_span.pads.zero f.saved.pads) ready
    ((f.done.path_header 0x1900 (by decide)).trans f.saved.number) common
  have salt : f.ok.head.salt.val = sa.val := (physical_salt f.lo f.hi f.ok).value
  have first : (Signer.PackValue.triple y.mem 0).toNat = f.ok.head.salt.val :=
    common 0 (by decide)
  exact ⟨path,typed,words_of_value (first.trans salt),salt,tail⟩

#print axioms words_of_value
#print axioms stored
#print axioms witness
end Alias29.U2752.Signer.Scan.PathWire.Selected
