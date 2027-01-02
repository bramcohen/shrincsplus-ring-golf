import VerifierRingWalk2752

/-! A child label occupies two full words and at most one bit in
the third. At the last sibling this bound must hold even when its
digit is zero and the saved mark passes straight through. -/
namespace Alias29.U2752.Verifier.RootWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

open RingWalk (Inputs ordered descend fields labels)

def Fits (x : Node) := x.high.toNat < 2

def amount (x : Node) := x.lo.toNat + x.mid.toNat * 2^64 + x.high.toNat * 2^128

theorem amount_lt {x : Node} (ok : Fits x) : amount x < 2^129 := by
  unfold amount
  unfold Fits at ok
  omega

def encode (x : Node) (ok : Fits x) : Uniform2754.Calls.Wire.Label := ⟨amount x,amount_lt ok⟩

theorem mark_fit (x : Fin (2^121*131)) : Fits (Unpack.node x.val) := by
  change (BitVec.ofNat 64 (x.val / 2^128)).toNat < 2
  rw [BitVec.toNat_ofNat]
  omega

theorem decode_fit (a : BitVec 256) : Fits (Unary.decode a 131) := by
  change ((rv64_remu (a.extractLsb' 128 64) 131#64) >>> (7 : Nat)).toNat < 2
  rw [BitVec.toNat_ushiftRight,rv64_remu_toNat _ _ (by decide),Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat,show 131 % 2^64 = 131 by decide]
  omega

theorem ordinary_fit (h : Hash) (hd b : Word) (n : Nat) (x : Node) (ok : Fits x) :
    Fits (Unary.ordinary h hd b n x) := by
  induction n generalizing x with
  | zero => exact ok
  | succ n ih => exact ih _ (decode_fit _)

theorem parent_fit (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) (p : Node × Node) :
    Fits (RingWalk.parent h a d i p) := ordinary_fit _ _ _ _ _ (decode_fit _)

/-- A nonzero row count guarantees at least one reduced owner pair
before exit. Only the last sibling can reach the opening untouched. -/
theorem descend_fit (h : Hash) (a : Accepted) (d : Inputs) (i : Nat) (x : Node)
    (mark : Fits (d.mark 0)) (initial : i = 0 → Fits x) :
    Fits (descend h a d i x).1 ∧ Fits (descend h a d i x).2 := by
  induction i generalizing x with
  | zero =>
    have first := initial rfl
    have last := ordinary_fit h d.header (RingWalk.otherBase a 0) (Forward.value a 0) _ mark
    rw [descend,ordered]
    split
    · exact ⟨first,last⟩
    · exact ⟨last,first⟩
  | succ i ih =>
    rw [descend]
    exact ih _ (fun _ => parent_fit _ _ _ _ _)

theorem labels_fit (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) :
    Fits (labels a w h).1 ∧ Fits (labels a w h).2 :=
  descend_fit h a (fields a w) 45 _ (mark_fit (w.marks ⟨0,by decide⟩))
    (fun e => False.elim (by omega))

theorem to_words {x : Node} (ok : Fits x) :
    Unpack.node (encode x ok).val = x := by
  have bound := ok
  unfold Fits at bound
  have lo : BitVec.ofNat 64 (amount x) = x.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,amount]
    omega
  have mid : BitVec.ofNat 64 (amount x / 2^64) = x.mid := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,amount]
    omega
  have high : BitVec.ofNat 64 (amount x / 2^128) = x.high := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,amount]
    omega
  change Unpack.node (amount x) = x
  rw [Unpack.node,lo,mid,high]

end Alias29.U2752.Verifier.RootWords
