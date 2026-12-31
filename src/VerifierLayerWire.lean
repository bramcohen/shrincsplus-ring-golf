import VerifierLayerPacket
import Alias29JointDefinitions
import VerifierRing2752

/-! The address and pair in the machine query are the counter-zero
wire address and two 128-bit nodes with clear high bits. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.FieldTree.Sr (wireHWots TAG_H_WOTS)
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open RingDigits (AtUnpack positions)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {s t : MachineState} {l : Fin 4} {p : Pair}

private theorem high (x : BitVec 128) : Images.FieldTree.nodeHiBit (x.setWidth 129) = 0 := by
  rw [Images.FieldTree.nodeHiBit, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_of_ge x 128 (by decide)]
  rfl

theorem Input.wire (e : Input s l p) : query s l p =
    wireHWots l.val (tree s l).toNat (leaf s l).toNat 0
      (p.1.setWidth 129) (p.2.setWidth 129) := by
  unfold query wireHWots
  apply congrArg (mkQuery 1 le_rfl)
  funext i
  have lim : l.val < 16 := by omega
  match i with
  | 0 => simp [packet, TAG_H_WOTS, high, Nat.mod_eq_of_lt lim, Nat.mod_eq_of_lt e.bound]
  | 1 => simp [packet]
  | 2 | 3 | 4 | 5 =>
    simp (disch := decide) [packet, Images.FieldTree.nodeLo0, Images.FieldTree.nodeLo1,
      Images.Startup.nodeLo0, Images.Startup.nodeLo1, BitVec.extractLsb'_setWidth_of_le]
  | _+6 => rfl

/-- Carry just the position words from the digest through the
unpacker and the intervening path. -/
theorem addresses {a : Accepted} {z : MachineState} (h : AtUnpack z t a)
    (keep : ∀ q : Word, 4320 ≤ q.toNat → q.toNat ≤ 4352 → s.getMem q = t.getMem q)
    (l : Fin 4) :
    let v := positions a
    let pos := BitVec.ofNat 64 v.1.val ||| (BitVec.ofNat 64 v.2.1.val <<< (9 : Nat)) |||
      (BitVec.ofNat 64 v.2.2.1.val <<< (19 : Nat)) ||| (BitVec.ofNat 64 v.2.2.2.val <<< (28 : Nat))
    tree s l = pos >>> shift l ∧ (leaf s l).toNat =
      [v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val].getD l.val 0 ∧
      (leaf s l).toNat < 4096 := by
  dsimp only
  have get (q : Word) (lo : 4320 ≤ q.toNat) (hi : q.toNat ≤ 4352) :
      s.getMem q = RingDigits.metadata z.mem a q :=
    (keep _ lo hi).trans (h.header q (by omega))
  constructor
  · rw [tree,get 4320 (by decide) (by decide)]
    rfl
  · have lo : ∀ i : Fin 4, 4320 ≤ (BitVec.ofNat 64 (4328+8*i.val)).toNat := by decide
    have hi : ∀ i : Fin 4, (BitVec.ofNat 64 (4328+8*i.val)).toNat ≤ 4352 := by decide
    rw [leaf,get _ (lo l) (hi l)]
    rcases cases4 l with rfl|rfl|rfl|rfl
    all_goals
      simp (disch := decide) only [RingDigits.metadata, Images.Fields.view, if_pos, if_neg,
        BitVec.toNat_ofNat]
      constructor
      · rw [Nat.mod_eq_of_lt (by omega)]
        rfl
      · omega

#print axioms Input.wire
#print axioms addresses
end Alias29.U2752.Verifier.LayerDraw
