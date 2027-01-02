import SignLogUpperWords2752

/-! The three logical heap header calculations. See SignLogUpperHeap2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open LowerFrames (header origin level)

theorem tip_header_base (l : Layer) (j : ℕ) (lo : count l / 2 ≤ j) (hi : j < count l) :
    (header l j (origin l j) (level l j)).toNat =
      256 + 4096*(layerNumber l).val + 65536*LowerFrames.leafIndex l j := by
  rw [header, if_neg (Nat.not_lt.mpr lo), LowerFrames.leaf_index lo hi,BitVec.or_comm]
  have tag : (choose l 0x100 0x1100 (0x2100 : Word)).toNat = 256 + 4096*(layerNumber l).val := by
    cases l <;> rfl
  have lt := LowerFrames.leafIndex_lt lo hi
  have lim : count l / 2 ≤ 1024 := by cases l <;> decide
  have site : (w (LowerFrames.leafIndex l j)).toNat = LowerFrames.leafIndex l j :=
    Nat.mod_eq_of_lt (by omega)
  rw [join_word _ _ 16 (by rw [tag]; omega) (by rw [site]; omega),tag,site]
  omega

theorem insert_flags (x a b c : Word) (n : ℕ) (small : x.toNat < 2^33)
    (hn : n < 8) (ha : a.toNat < 2) (hb : b.toNat < 2) (hc : c.toNat < 2) :
    (x ||| (w n <<< (33 : ℕ)) ||| (a <<< (40 : ℕ)) ||| (b <<< (41 : ℕ)) |||
      (c <<< (42 : ℕ))).toNat =
    x.toNat + 2^33*n + 2^40*(a.toNat + 2*b.toNat + 4*c.toNat) := by
  have e : (w n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have e1 := join_word x (w n) 33 small (by rw [e]; omega)
  have e2 := join_word (x ||| (w n <<< (33 : ℕ))) a 40 (by rw [e1,e]; omega) (by omega)
  have e3 := join_word (x ||| (w n <<< (33 : ℕ)) ||| (a <<< (40 : ℕ))) b 41
    (by rw [e2,e1,e]; omega) (by omega)
  rw [join_word _ c 42 (by rw [e3,e2,e1,e]; omega) (by omega),e3,e2,e1,e]
  omega

theorem repeat_header (x : Word) (l : UpperModel.Inputs) (k : Fin 3) (j : Fin 1024)
    (n : Fin 8) (a : Ans) (eq : x.toNat = (Atom.first j n).word l k) :
    (Signer.Scan.Attached.Route.LowerCall.Tip.tag x).toNat = (Atom.again j n a).word l k := by
  rw [Signer.Scan.Attached.Route.LowerCall.Tip.tag,BitVec.toNat_add,
    bv_shl_shr_toNat _ _ (by decide), show (2048 : Word).toNat = 2048 from rfl,eq]
  simp only [Atom.word]
  omega

theorem merge_word (x y z : Word) (hx : x.toNat < 1024) (hy : y.toNat < 10)
    (hz : z.toNat < 65536) :
    ((x <<< (16 : ℕ)) ||| (y <<< (28 : ℕ)) ||| z).toNat =
      z.toNat + 65536*x.toNat + 2^28*y.toNat := by
  rw [BitVec.or_assoc, BitVec.or_comm (y <<< (28 : ℕ)), ← BitVec.or_assoc,
    BitVec.or_comm (x <<< (16 : ℕ))]
  have e := join_word z x 16 hz (by omega)
  rw [join_word _ y 28 (by rw [e]; omega) (by omega), e]
  omega

theorem merge_header (l : Layer) (j d : ℕ) (hd : d < height l) (internal : j < count l / 2)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    (header l j (origin l j) (level l j)).toNat =
      512 + 4096*(layerNumber l).val + 65536*(j-2^d) + 2^28*(height l-1-d) := by
  obtain ⟨orig,lev⟩ := row_position l d j hd lo hi
  have tag : (choose l 0x200 0x1200 (0x2200 : Word)).toNat = 512 + 4096*(layerNumber l).val := by
    cases l <;> rfl
  have lim : count l / 2 ≤ 1024 := by cases l <;> decide
  have hb := (height_bounds l).2
  have sub : (w j - w (2^d)).toNat = j-2^d := by
    rw [BitVec.toNat_sub]
    simp only [w,BitVec.toNat_ofNat]
    omega
  have h : (w (height l-1-d)).toNat = height l-1-d := Nat.mod_eq_of_lt (by omega)
  rw [header,if_pos internal,orig,lev,merge_word _ _ _ (by rw [sub]; omega)
    (by rw [h]; omega) (by rw [tag]; omega),tag,sub,h]

#print axioms tip_header_base
#print axioms insert_flags
#print axioms repeat_header
#print axioms merge_word
#print axioms merge_header
end Alias29.U2752.LogHeap.Logical.Upper
