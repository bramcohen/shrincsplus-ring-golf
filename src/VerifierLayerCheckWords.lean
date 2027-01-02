import VerifierLayerRank2752
import VerifierTopWords

/-! Fields 140 to 143 supply the leaf-sibling quotient. The low
digit is the draw carry. The last field group can be incomplete. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open Last (wide)
open LayerDraw (Decoded row cases4)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

def record (l : Fin 4) := BitVec.ofNat 64 (8192 + 32*(139 + l.val))
def quotient (s : MachineState) (l : Fin 4) :=
  wide (s.getMem (record l)) (s.getMem (record l + 8))

def fieldRadix (l : Fin 4) :=
  let field := fixed (140 + l.val)
  field.getD 0 0 * 2^(field.getD 2 0)

def shift (l : Fin 4) := [56,55,55,56].getD l.val 0
def radix (l : Fin 4) := 131 * 2^(64 + shift l)
def sibling (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val) :=
  quotient s l * newCT l.val + v.carry

theorem room : ∀ l : Fin 4, radix l ≤ fieldRadix l * newCT l.val ∧
    fieldRadix l * newCT l.val < 2^128 := by decide +kernel

variable {s t : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

theorem recover {n : Nat} (hn : n < radix l)
    (q : quotient s l = n / newCT l.val) (carry : v.carry = n % newCT l.val) :
    quotient s l < fieldRadix l ∧ sibling s l v = n := by
  have pos := (Draw.widths l.val l.isLt).2.2.2.2.1
  rw [sibling,q,carry]
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr (hn.trans_le (room l).1),
    Nat.div_add_mod' n (newCT l.val)⟩

theorem fits (d : Decoded s t l x v) (q : quotient s l < fieldRadix l) :
    sibling s l v < 2^128 := by
  have last := Nat.mul_le_mul_right (newCT l.val) (Nat.succ_le_of_lt q)
  rw [Nat.succ_mul] at last
  have carry := (Draw.readback l.isLt d.accepted).1
  have cap := (room l).2
  unfold sibling
  omega

theorem stored (d : Decoded s t l x v) : quotient t l = quotient s l := by
  have bounds : ∀ j : Fin 4, 12640 ≤ (record j).toNat ∧ (record j).toNat < 16384 ∧
      12640 ≤ (record j + 8).toNat ∧ (record j + 8).toNat < 16384 := by decide
  obtain ⟨a,b,c,f⟩ := bounds l
  rw [quotient, d.outside (record l) (by omega) (by intro h; rw [h] at a; contradiction)
    (Or.inl b), d.outside (record l + 8) (by omega) (by intro h; rw [h] at c; contradiction)
    (Or.inl f)]
  rfl

theorem high (a b : Word) (l : Fin 4) :
    (b >>> ((BitVec.ofNat 64 (shift l)).toNat % 64)).ult 131#64 = true ↔
      wide a b < radix l := by
  have sh : ∀ i : Fin 4, (BitVec.ofNat 64 (shift i)).toNat % 64 = shift i := by decide
  have limit : ∀ i : Fin 4, radix i = 2^64 * (131 * 2^shift i) := by decide +kernel
  rw [sh, BitVec.ult_iff_toNat_lt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (131#64).toNat = 131 from rfl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), limit, wide]
  have := a.isLt
  omega

end Alias29.U2752.Verifier.LayerCheck
