import VerifierDescriptorRead
import VerifierDescriptorDispatch

/-! The verifier's fixed table and four path rows, as read by
the two expand loops. All indices here are zero based. -/
namespace Alias29.U2752.Verifier.Descriptors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

/-- The four LDs at offsets 0, 8, 16 and 24. -/
structure Record (s : MachineState) (p : Word) (r pos n m : Nat) : Prop where
  radix : s.getMem p = BitVec.ofNat 64 r
  start : s.getMem (p+8) = BitVec.ofNat 64 pos
  width : s.getMem (p+16) = BitVec.ofNat 64 n
  modulus : s.getMem (p+24) = BitVec.ofNat 64 m

def Fixed (s : MachineState) (i : Fin 143) :=
  Record s (slot descriptors i.val) ((fixed (i.val+1)).getD 0 0)
    ((fixed (i.val+1)).getD 1 0) (Combine.fixedWidth i.val) ((fixed (i.val+1)).getD 3 0)

def Path (s : MachineState) (k : Fin 4) (j : Fin 36) :=
  Record s (slot (pathBase k) j.val) ((pathRow k.val).getD (4*j.val) 0)
    ((pathRow k.val).getD (4*j.val+1) 0) (Combine.pathWidth k.val j.val)
    ((pathRow k.val).getD (4*j.val+3) 0)

structure Tables (s : MachineState) : Prop where
  field : ∀ i, Fixed s i
  path : ∀ k j, Path s k j

variable {s t : MachineState} {a i : Nat}

private theorem four {xs : List Nat} (h : Images.At s a (words xs))
    (room : i+4 ≤ xs.length) (al : a%8 = 0) (bound : a + 8*xs.length < 2^64) :
    Record s (BitVec.ofNat 64 (a+8*i))
      (xs.getD i 0) (xs.getD (i+1) 0) (xs.getD (i+2) 0) (xs.getD (i+3) 0) := by
  have next (j : Nat) (hj : j < 4) := word_read (i := i+j) h (by omega) al bound
  have read (j : Nat) (hj : j < 4) :
      s.getMem (BitVec.ofNat 64 (a+8*i) + BitVec.ofNat 64 (8*j)) =
      BitVec.ofNat 64 (xs.getD (i+j) 0) := by
    rw [← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_add]
    exact next j hj
  exact ⟨word_read h (by omega) al bound, read 1 (by decide),
    read 2 (by decide), read 3 (by decide)⟩

private theorem fields (src : Images.At s base data) (i : Fin 143) : Fixed s i := by
  have h : Images.At s (base + (routines ++ rowData).length) fieldData :=
    src.left.left.left.right
  rw [List.length_append, before_size.1, before_size.2.1] at h
  have width : ∀ i : Fin 143, (fixed (i.val+1)).length = 4 := by decide +kernel
  have r := row (a := descriptors) (f := fun j => fixed (j+1)) h width i
  rw [← Nat.mul_assoc] at r
  have q := four (i := 0) r (by rw [width i]) (by unfold descriptors base; omega)
    (by rw [width i]; unfold descriptors base; omega)
  exact q

private theorem pathsAt (src : Images.At s base data) (k : Fin 4) (j : Fin 36) :
    Path s k j := by
  have h : Images.At s (base + (routines ++ rowData ++ fieldData).length) pathData :=
    src.left.left.right
  rw [List.length_append, List.length_append, before_size.1, before_size.2.1,
    before_size.2.2.1] at h
  have r := row (a := paths) (f := pathRow) (m := 144) h (fun k => (profiles k).2) k
  rw [← Nat.mul_assoc] at r
  have q := four (a := pathBase k) (i := 4*j.val) r
    (by rw [(profiles k).2]; omega)
    (by unfold pathBase paths descriptors base; omega)
    (by rw [(profiles k).2]; unfold pathBase paths descriptors base; omega)
  rw [← Nat.mul_assoc] at q
  exact q

theorem tables (src : Images.At s base data) : Tables s := ⟨fields src, pathsAt src⟩

theorem initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    Tables (initialState (submission kg sg image) .verify input) := by
  have src : Images.At (initialState (submission kg sg image) .verify input)
      (dataBase image) data :=
    (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  exact tables src

end Alias29.U2752.Verifier.Descriptors
