import SignLogUpperReplay2752
import SignLogCapRowBoot2752

/-! See SignLogUpperCarry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (Request cursor depth row Fields shift)
open Attached.Route.LowerCall (parent Preserved Safe)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ links_zero shape_zero)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber judgeIndex OffersAt together FinishAt Won)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.LogRows (upperDigits digit upper_bound digit_bound)
open Uniform2752.CountScreen (newCT)
open Issue (Prefix)
open Retry.A5 (CallSide chosenAt)
open LowerLeaf (seedWords)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
variable {l : Layer} {p : Place} {v s t d r b c : MachineState} {h g : Hash} {y : ℕ}

open Stores.UpperOffer (query words)
open ShrincsGolfCandidate.S2795.Wire (query_word)

theorem tree_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem 4320 >>> shift l = BitVec.ofNat 64 (treeNumber p l) := by
  have eq := OfferWire.shifted f (layerNumber l).castSucc
  cases l <;> exact eq

theorem digit_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem (parent l).offset = BitVec.ofNat 64 (digit p (rowIndex l)) := by
  have eq := f.digitAt (rowIndex l)
  cases l <;> exact eq

theorem upper_word (f : OfferWire.FieldsAt s p) (l : Layer) :
    s.getMem 4320 >>> (parent l).shift = BitVec.ofNat 64 (upperDigits p (rowIndex l)) := by
  have eq := OfferWire.shifted f (rowIndex l)
  cases l <;> exact eq

theorem offers (f : OfferWire.FieldsAt s p) (l : Layer) : OffersAt p l s := by
  intro z fr
  have atZ : OfferWire.FieldsAt z p := by
    refine ⟨?_,fun i => ?_⟩
    · rw [fr 4320 (by unfold Safe; decide),f.pos]
    · rw [fr _ (by fin_cases i <;> unfold Safe <;> decide),f.digitAt]
  rw [show judgeIndex l = (rowIndex l).val by cases l <;> rfl]
  apply Packets.offer_permitted p (rowIndex l) rfl
  · rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words,digit_word atZ,
      show (parent l).tag = BitVec.ofNat 64 (4+256*(rowIndex l).val) by cases l <;> rfl,
      OfferWire.tag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := digit_bound p (rowIndex l)
    have := (rowIndex l).isLt
    omega
  · rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words,upper_word atZ,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper_bound _ _)]

abbrev Req (v : MachineState) (p : Place) (l : Layer) (s : MachineState) :=
  Request LogCap.extra (canonical v p) (canonical v p) p (2^25-1) 25 l s

theorem seed_eq (req : Req v p l s) : seedWords s = seedWords v := by
  let a := BitVec.ofNat 256 p.1.val
  have eq (q : Word) (hq : q = 16 ∨ q = 24) : s.getMem q = v.getMem q := by
    rw [req.extra q (.inl (.inr (.inl hq)))]
    refine Eq.trans (Stores.attached_frame' (t := pay v 0 a p) rfl rfl
      (paid_decode v 0 a p).1 q ?_) ?_
    · rcases hq with rfl|rfl <;> unfold Stores.Unwritten Alias29.Images.Fields.Outside <;> decide
    · rcases hq with rfl|rfl <;> rfl
  rw [seedWords,eq 24 (.inr rfl),eq 16 (.inl rfl)]
  rfl

theorem index_eq (req : Req v p l s) :
    s.getReg .x11 = BitVec.ofNat 64 (treeNumber p l) :=
  req.treeIndex.trans (tree_word (OfferWire.fields req.coords req.fields) l)

theorem same_side (a : Req v (basePlace p l) l s) (b : Req v (chosenAt p l) l t)
    (same : s.getMem 0x18f0 = t.getMem 0x18f0) : CallSide l s t := by
  have x := OfferWire.fields a.coords a.fields
  have z := OfferWire.fields b.coords b.fields
  refine ⟨?_,?_,same,a.pad.trans b.pad.symm,?_⟩
  · rw [digit_word x,digit_word z]
    cases l <;> rfl
  · rw [upper_word x,upper_word z]
    cases l <;> rfl
  · rw [a.cursor,b.cursor]
    cases l <;> rfl

#print axioms tree_word
#print axioms digit_word
#print axioms upper_word
#print axioms offers
#print axioms seed_eq
#print axioms index_eq
#print axioms same_side
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
