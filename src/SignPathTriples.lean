import SignPathWire

/-! The packer's path inputs are 24-byte triples. The third word is
initially zero at all 36 addresses. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open HT3 (value low high)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

def pad (i : Fin 36) : Word := addr i + 16

def ZeroPads (s : MachineState) := ∀ i, s.getMem (pad i) = 0

theorem pad_nat (i : Fin 36) : (pad i).toNat = 0x70d90 + 24*i.val := by
  rw [pad,addr,HT3.word,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (16 : Word).toNat = 16 from rfl]
  omega

theorem initial_zero (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ZeroPads (initialState legacy2752 .sign input) := by
  intro i
  have hd : dataBase (legacy2752.image .sign) = 0xff6000 := base_eq
  have hl : (legacy2752.image .sign).data.length = 40960 := data_length
  exact initialState_sign_getMem_zero legacy2752 input _ rfl rfl (by rw [pad_nat]; omega)
    (by rw [hd,pad_nat]; omega) (by rw [hd,hl]; decide)

theorem field_size (k : Fin 4) (i : Fin 36) :
    2^104 * Verifier.pathRadix (Wire.pathMod k i) ≤ 2^128 := by
  obtain ⟨_,lim,_,radix⟩ := Verifier.path_moduli k _ (Wire.pathMod_mem k i)
  rw [radix]
  split
  · decide
  · have := Nat.div_le_self (8585216 + Wire.pathMod k i - 1) (Wire.pathMod k i)
    omega

theorem triple {t : MachineState} {i : Fin 36} {v : Nat} (z : ZeroPads t)
    (eq : words t (addr i) = (low v,high v)) (small : v < 2^128) :
    (t.getMem (addr i + 16) ++ (t.getMem (addr i + 8) ++ t.getMem (addr i))).toNat = v := by
  obtain ⟨lo,hi⟩ := Prod.mk.inj eq
  rw [show t.getMem (addr i + 16) = 0 from z i,lo,hi,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt ((high v) ++ (low v)).isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (low v).isLt,
    Nat.shiftLeft_eq,Nat.shiftLeft_eq,show (0 : Word).toNat = 0 from rfl,
    low,high,HT3.word,HT3.word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Walk.triples {p : Place} {t : MachineState} (w : Walk p t) (bound : w.Bounded)
    (z : ZeroPads t) :
    ∃ path : (i : Fin 36) → Fin (2^104 * Verifier.pathRadix (Wire.pathMod (profile p) i)),
      ∀ i, (t.getMem (addr i + 16) ++ (t.getMem (addr i + 8) ++ t.getMem (addr i))).toNat =
          (path i).val ∧
        ∃ x, ∃ h : w.Source i x,
          path i = Wire.pathField (profile p) i (value x.1 x.2) (bound i x h) := by
  obtain ⟨path,eq⟩ := w.fields bound
  exact ⟨path,fun i => ⟨triple z (eq i).1 (lt_of_lt_of_le (path i).isLt (field_size _ _)),(eq i).2⟩⟩

#print axioms initial_zero
#print axioms Walk.triples
end Alias29.U2752.Signer.Scan.PathWire
