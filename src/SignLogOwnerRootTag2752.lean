import SignLogOwnerBucketRead2752
import JoinLabelWords

/-! At the owner root the supplier tag is determined by the low limb.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.JoinLabel (compute weight rem_val)
open Alias29.U2752.LogHeads.Append (pointer other_link)
open Alias29.U2752.LogHeads.Scan (label)
open PathWire (Occupied CommonRecords)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {p : Word} {h : Height} {c : Nat → Nat}

def rootTag (x : Word) : Fin 128 := ⟨x.toNat % 128,Nat.mod_lt _ (by decide)⟩

theorem root_compute (x y : Word) :
    compute 120 128 x y = BitVec.ofNat 64 (rootTag x).val := by
  have fit : Uniform2752.JoinLabel.Fits 128 := by unfold Uniform2752.JoinLabel.Fits; decide
  apply BitVec.eq_of_toNat_eq
  rw [compute,show weight 128 = 0#64 by decide,BitVec.zero_mul,BitVec.add_zero,
    rem_val fit,rem_val fit,Nat.mod_mod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (show (rootTag x).val < 2^64 from (rootTag x).isLt.trans (by decide))] <;> rfl

def Tagged (s : MachineState) (p : Word) :=
  pointer s (p+24) = BitVec.ofNat 64 (rootTag (s.getMem p)).val

theorem common_tag (live : CommonRecords h c s t) (used : Occupied h c s p)
    (a : Tagged s p) (b : Tagged t p) (l : s.getReg .x20 = p) (r : t.getReg .x20 = p) :
    label s = BitVec.ofNat 64 (rootTag (s.getMem p)).val ∧
    label t = BitVec.ofNat 64 (rootTag (s.getMem p)).val := by
  have low : t.getMem p = s.getMem p := (Prod.mk.inj (live.label p used)).1
  unfold Tagged at a b
  rw [label,label,l,r,a,b,low]
  exact ⟨rfl,rfl⟩

theorem tag_preserved (entry : Entry p) (w : BitVec 32) :
    pointer (s.setWord32 (p+28) w) (p+24) = pointer s (p+24) := by
  have span : TopSeek.Span p 32 := ⟨entry.2.2,entry.2.1.trans (by decide)⟩
  exact other_link (span.load 28 (by decide) (by decide)) (span.load 24 (by decide) (by decide))
    (by simp) w

#print axioms root_compute
#print axioms common_tag
#print axioms tag_preserved
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
