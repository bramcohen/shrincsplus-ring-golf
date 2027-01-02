import VerifierOrderParent

/-! Identify the actual packet with the path-merge reference query. -/
namespace Alias29.U2752.Verifier.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.Startup
open Keygen.RootPackets (Pair)
set_option autoImplicit false

variable {s t : MachineState} {p : Pair}

private theorem header_value (kind layer : Fin 16)
    (tag : (s.getReg .x26).toNat = kind.val * 2^8 + layer.val * 2^12)
    (index : (s.getReg .x22).toNat / 2 < 4096) (height : (s.getReg .x28).toNat < 32) :
    header s = BitVec.ofNat 64 (kind.val * 2^8 + layer.val * 2^12 +
      (s.getReg .x22).toNat / 2 * 2^16 + (s.getReg .x28).toNat * 2^28) := by
  have idx : s.getReg .x22 >>> 1 = BitVec.ofNat 64 ((s.getReg .x22).toNat / 2) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have val (a : Word) : BitVec.ofNat 64 a.toNat = a := by simp
  unfold header
  conv_lhs => rw [← val (s.getReg .x26), tag, idx, ← val (s.getReg .x28)]
  rw [bv_or_shift_eq_add (k := 16) (a := kind.val * 2^8 + layer.val * 2^12)
      (b := (s.getReg .x22).toNat / 2) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 28)
      (a := kind.val * 2^8 + layer.val * 2^12 + (s.getReg .x22).toNat / 2 * 2^16)
      (b := (s.getReg .x28).toNat) (by omega) (by decide) (by omega)]

private theorem no_high (x : Node) : PathMerge.high (x.setWidth 129) = 0 := by
  simp [PathMerge.high]

-- Keep the field weights symbolic while cancelling the absent fields.
private theorem assemble {k l i h step u v a b c d e f : ℕ}
    (hk : k < 16) (hl : l < 16) (hi : i < 4096) (hh : h < 32)
    (hs : step = 0) (hu : u = 0) (hv : v = 0) :
    k % 16 * a + l % 16 * b + i % 4096 * c + h % 32 * d + step % 128 * e +
      (u + 2*v) % (2^24) * f = k*a + l*b + i*c + h*d := by
  simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hh, hs, hu, hv]

private theorem circuit_first (p : Pair) (kind layer : Fin 16)
    (tag : (s.getReg .x26).toNat = kind.val * 2^8 + layer.val * 2^12)
    (index : (s.getReg .x22).toNat / 2 < 4096) (height : (s.getReg .x28).toNat < 32) :
    header s = (PathMerge.circuit kind.val layer.val (s.getReg .x27).toNat
      ((s.getReg .x22).toNat / 2) (s.getReg .x28).toNat 0
      (p.1.setWidth 129) (p.2.setWidth 129)).words 0 := by
  refine (header_value kind layer tag index height).trans ?_
  symm
  refine (PathMerge.circuit_header _ _ _ _ _ _ _ _).trans (congrArg (BitVec.ofNat 64) ?_)
  exact assemble kind.isLt layer.isLt index height
    rfl (no_high p.1) (no_high p.2)

-- Match the word indices before specializing to the circuit header.
private theorem identify (s : MachineState) (p : Pair) (w : ℕ → Word)
    (first : header s = w 0) (tree : s.getReg .x27 = w 1)
    (lo : nodeLo0 p.1 = w 2) (hi : nodeLo1 p.1 = w 3)
    (lo' : nodeLo0 p.2 = w 4) (hi' : nodeLo1 p.2 = w 5)
    (pad : ∀ n, 0 = w (n+6)) : words s p = w := by
  funext j
  match j with
  | 0 => exact first
  | 1 => exact tree
  | 2 => exact lo
  | 3 => exact hi
  | 4 => exact lo'
  | 5 => exact hi'
  | n + 6 => exact pad n

private theorem input_eq (s : MachineState) (p : Pair) (q : PathMerge.Pair)
    (first : header s = q.words 0) (tree : s.getReg .x27 = q.indexWord)
    (left : q.left = p.1.setWidth 129) (right : q.right = p.2.setWidth 129) :
    mkQuery 1 le_rfl (words s p) = q.query := by
  have limbs (x : Node) (y : BitVec 129) (e : y = x.setWidth 129) :
      nodeLo0 x = y.extractLsb' 0 64 ∧ nodeLo1 x = y.extractLsb' 64 64 := by
    rw [e, BitVec.extractLsb'_setWidth_of_le (by decide),
      BitVec.extractLsb'_setWidth_of_le (by decide)]
    exact ⟨rfl, rfl⟩
  have l := limbs _ _ left
  have r := limbs _ _ right
  have eq := identify s p q.words first tree l.1 l.2 r.1 r.2 (fun _ => rfl)
  exact congrArg (mkQuery 1 le_rfl) eq

/-- With the address fields in range, the actual packet is precisely
the reference circuit query with step zero and zero-extended children. -/
theorem circuit_words (s : MachineState) (p : Pair) (kind layer : Fin 16)
    (tag : (s.getReg .x26).toNat = kind.val * 2^8 + layer.val * 2^12)
    (index : (s.getReg .x22).toNat / 2 < 4096) (height : (s.getReg .x28).toNat < 32) :
    mkQuery 1 le_rfl (words s p) = (PathMerge.circuit kind.val layer.val (s.getReg .x27).toNat
      ((s.getReg .x22).toNat / 2) (s.getReg .x28).toNat 0
      (p.1.setWidth 129) (p.2.setWidth 129)).query :=
  input_eq s p _ (circuit_first p kind layer tag index height)
    (show s.getReg .x27 = BitVec.ofNat 64 (s.getReg .x27).toNat by simp) rfl rfl

theorem AtParent.circuit (a : AtParent s t p) (kind layer : Fin 16)
    (tag : (s.getReg .x26).toNat = kind.val * 2^8 + layer.val * 2^12)
    (index : (s.getReg .x22).toNat / 2 < 4096) (height : (s.getReg .x28).toNat < 32) :
    hashInput t = (PathMerge.circuit kind.val layer.val (s.getReg .x27).toNat
      ((s.getReg .x22).toNat / 2) (s.getReg .x28).toNat 0
      (p.1.setWidth 129) (p.2.setWidth 129)).query :=
  a.input.trans (circuit_words s p kind layer tag index height)

end Alias29.U2752.Verifier.Order
