import SignRingToMenu
import SignLookupTable

/-! The packed degree bytes read by the ordinary ring are the ones
in the 2,752-byte image. Only the 45 bytes below the guard matter. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2754.Calls (cap)
open Stores.RingMeta (capAt)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000

private theorem block157 (xs : List Nat) (hb : 157 < xs.length)
    (check : ∀ j : Fin 45, BitVec.ofNat 8 (xs[157] >>> (8*(56+j.val))) = BitVec.ofNat 8 (cap j.val))
    (j : Nat) (hj : j < 45) :
    (xs.flatMap dataBlock)[0x9d38+j]? = some (BitVec.ofNat 8 (cap j)) := by
  rw [show 0x9d38+j = 256*157+(56+j) by omega, dataBlock_get xs _ _ hb (by omega),
    show BitVec.ofNat 8 (xs[157] >>> (8*(56+j))) = BitVec.ofNat 8 (cap j) from check ⟨j,hj⟩]

theorem image_caps (j : Nat) (hj : j < 45) :
    image.data[0x9d38+j]? = some (BitVec.ofNat 8 (cap j)) := by
  refine block157 _ ?_ ?_ _ hj
  · decide
  · decide +kernel

theorem Caps.of_data {s : MachineState} (data : Images.At s 0xff6000 image.data) :
    Caps s := by
  intro j hj
  have hi : 0x9d38+j < image.data.length := by rw [data_length]; omega
  have rd := image_caps j hj
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at rd
  unfold capAt
  rw [show 0xfffd38+j = 0xff6000+(0x9d38+j) by omega, data _ hi, rd]

/-- Transport the cap bytes by their six containing doublewords. -/
theorem Caps.of_frame {s t : MachineState} (caps : Caps s)
    (frame : ∀ a : Word, 0xfffd38 ≤ a.toNat → a.toNat < 0xfffd65 → a.toNat % 8 = 0 →
      t.getMem a = s.getMem a) : Caps t := by
  intro j hj
  rw [← caps j hj, MachineState.getByte, MachineState.getByte, frame] <;>
    rw [alignToDword_toNat, capAt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 0xfffd38+j < 2^64)] <;> omega

theorem Caps.transfer {s t : MachineState} (caps : Caps s)
    (frame : ∀ a, RetryWord a → t.getMem a = s.getMem a) : Caps t :=
  caps.of_frame fun a lo _ _ => frame a (.inr (by omega))

theorem Caps.loaded (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Caps (initialState legacy2752 .sign input) :=
  Caps.of_data (initial_data input)

theorem from_loaded (h : Hash) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    {s : MachineState} {d : Nat}
    (keep : ∀ a : Word, 0xfffd38 ≤ a.toNat → a.toNat < 0xfffd65 → a.toNat % 8 = 0 →
      s.getMem a = (initialState legacy2752 .sign input).getMem a)
    (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) :
    ∃ t, Run h s t (price d 44) ∧ MenuReady d s t :=
  to_menu h pc state ht lo hi ((Caps.loaded input).of_frame keep)

#print axioms from_loaded
#print axioms image_caps
#print axioms Caps.of_data
#print axioms Caps.transfer
end Alias29.U2752.Signer.Scan.RingRows
