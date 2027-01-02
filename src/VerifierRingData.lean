import VerifierRingCode

/-! The five packed alphabets and the radix word in the 2,752-byte
verifier's own data. These are the absolute addresses used by ringDigits. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

structure Tables (s : MachineState) : Prop where
  top : Reads s Alphabet.top 255 16670720
  second : Reads s Alphabet.second 255 16671230
  middle : Reads s Alphabet.middle 1445 16671740
  last : Reads s Alphabet.last 2025 16674630
  guard : Reads s Alphabet.guard 255 16678680
  power : s.getMem 16679424 = radix

variable {s t : MachineState}

theorem Tables.keep (tab : Tables s) (h : Preserve s t) : Tables t :=
  ⟨h.reads tab.top (by decide) (by decide),
   h.reads tab.second (by decide) (by decide),
   h.reads tab.middle (by decide) (by decide),
   h.reads tab.last (by decide) (by decide),
   h.reads tab.guard (by decide) (by decide),
   (h _ (by unfold Outside; decide)).trans tab.power⟩

private theorem powerAt (h : Images.At s 16679424 (little (255^6))) :
    s.getMem 16679424 = radix := by
  apply Images.word64 s 16679424 radix (by decide) (by decide)
  intro j hj
  rw [h j (by rw [little, Images.unpack_len]; exact hj)]
  interval_cases j <;> rfl

theorem tables (d : Images.At s base data) : Tables s := by
  have r : Images.At s base routines := d.left.left.left.left.left
  have power := r.left.left.right
  simp only [base, List.length_append, List.length_replicate, List.length_drop,
    List.length_take, Images.alphabet, Images.ro, Images.unpack_len] at power
  have a : Images.At s base Images.alphabet := r.left.left.left.left.left
  have a0 := a.left.left.left.left
  have a1 := a.left.left.left.right
  have a2 := a.left.left.right
  have a3 := a.left.right
  have a4 := a.right
  simp only [List.length_append, Images.unpack_len] at a1 a2 a3 a4
  exact ⟨Images.packedHalf (n := 255) a0 (by decide) (by decide),
    Images.packedHalf (n := 255) a1 (by decide) (by decide),
    Images.packedHalf (n := 1445) a2 (by decide) (by decide),
    Images.packedHalf (n := 2025) a3 (by decide) (by decide),
    Images.packedHalf (n := 255) a4 (by decide) (by decide), powerAt power⟩

theorem fromLoader {a : BitVec 256} {kg sg : Image} {input : ShrincsGolf.Input size .verify}
    (h : Locate.Frame (initialState (submission kg sg image) .verify input) a s) : Tables s := by
  let z := initialState (submission kg sg image) .verify input
  have src : Images.At z (dataBase image) data :=
    (U2752.loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  apply tables
  intro j hj
  have hi : j < 106496 := hj.trans_eq data_size.1
  let w := alignToDword (BitVec.ofNat 64 (base+j))
  have lo : 5168 ≤ w.toNat := by
    unfold w
    rw [alignToDword_toNat, BitVec.toNat_ofNat]
    unfold base
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have eq : s.getMem w = z.getMem w := h.mem w (by omega)
    (by intro e; rw [e] at lo; exact (by decide : ¬5168 ≤ (4384#64).toNat) lo)
    (by intro e; rw [e] at lo; exact (by decide : ¬5168 ≤ (4392#64).toNat) lo)
  rw [←src j hj]
  unfold MachineState.getByte
  rw [eq]

end Alias29.U2752.Verifier.RingDigits
