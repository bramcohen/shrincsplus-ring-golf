import Uniform2752JoinLeafNumber
import Uniform2752JoinHeader

/-! The installed header identifies the logical producer. For a
tip this is the base word before the slot and endpoint bits are set. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}
variable {T : Tree}

private theorem packed (tag x y : Word) (low : tag.toNat < 2^16)
    (smallX : x.toNat < 1024) (smallY : y.toNat < 10) :
    ((x <<< (16 : Nat)) ||| (y <<< (28 : Nat)) ||| tag).toNat =
      tag.toNat + 65536*(x.toNat + 4096*y.toNat) := by
  have a := Uniform2752.JoinHeader.put (y := x) low (by omega)
  have b := Uniform2752.JoinHeader.put (y := y) (k := 28)
    (lt_of_eq_of_lt a (by omega)) (by omega)
  rw [BitVec.or_comm _ tag,← BitVec.or_assoc,b]
  omega

theorem inner_header (hl : T.layer = layer l) (lo : 1 ≤ j) (hi : j < count l/2) :
    LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j) =
      w (Uniform2752.JoinPackets.header (T.producer j) (Uniform2752.JoinClean.pack 0 0)) := by
  have := count_le l
  have eq := layer_count l
  have valid : 1 ≤ j ∧ j < 2*leaves T.layer := by rw [hl];omega
  have mid : j < leaves T.layer := by rw [hl];omega
  have pos := position_nat (l := l) lo (by omega)
  have low := Nat.log2_self_le (by omega : j ≠ 0)
  have idx : (w j - LowerFrames.origin l j).toNat = Uniform2752.JoinHeap.index j := by
    rw [BitVec.toNat_sub,small (by omega),LowerFrames.origin,pos.1,Uniform2752.JoinHeap.index];omega
  have lvl : (LowerFrames.level l j).toNat = level T.layer j := by
    rw [hl];exact pos.2 (by omega)
  have tag : (LowerFrames.choose l (0x200 : Word) 0x1200 0x2200).toNat =
      256*(2 + 16*T.layer.val) := by rw [hl];cases l <;> rfl
  have := T.layer.isLt
  apply BitVec.eq_of_toNat_eq
  rw [LowerFrames.header,if_pos hi,packed _ _ _ (by rw [tag];omega)
    (by rw [idx];exact (inner lo mid).1) (by rw [lvl];exact (inner lo mid).2.1),
    tag,idx,lvl,w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Uniform2752.JoinPackets.fits _ _)]
  rw [Tree.producer,dif_pos valid,dif_pos mid]
  change _ = 256*(2+16*(T.layer.val+16*(Uniform2752.JoinHeap.index j+4096*(level T.layer j+32*(0+128*0)))))
  omega

theorem tip_header (hl : T.layer = layer l) (lo : count l/2 ≤ j) (hi : j < count l) :
    (LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j)).toNat =
      Uniform2752.JoinHeader.base (T.producer j) := by
  have eq := layer_count l
  have := sizes (layer l)
  have valid : 1 ≤ j ∧ j < 2*leaves T.layer := by rw [hl];omega
  have mid : ¬ j < leaves T.layer := by rw [hl];omega
  have tag : (LowerFrames.choose l (0x100 : Word) 0x1100 0x2100).toNat =
      256*(1 + 16*T.layer.val) := by rw [hl];cases l <;> rfl
  have := T.layer.isLt
  have bound := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  rw [LowerFrames.header,if_neg (by omega),BitVec.or_comm,Uniform2752.JoinHeader.put
    (by rw [tag];omega) (by rw [leaf_number lo hi];omega),leaf_number lo hi,tag,
    Tree.producer,dif_pos valid,dif_neg mid]
  change _ = 256*(1+16*(T.layer.val+16*(leaf T.layer j+4096*0)))
  rw [hl]
  omega

#print axioms inner_header
#print axioms tip_header
end
end Alias29.U2752.JoinSweep
