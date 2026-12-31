import SignPackWire

/-! Final observations on the winning visit. See SignLogReaderJoint2752 §3. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Wire (fields Sig2752)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- One writer and the preservation of all three limbs up to pack entry. -/
structure Write (m : Memory) (i value : Nat) : Prop where
  observed : ∃ u : Memory, (triple u i).toNat = value ∧
    m (addr i) = u (addr i) ∧ m (addr i + 8) = u (addr i + 8) ∧
    m (addr i + 16) = u (addr i + 16)

theorem Write.value {m : Memory} {i v : Nat} (w : Write m i v) : (triple m i).toNat = v := by
  obtain ⟨u,eq,a,b,c⟩ := w.observed
  rw [triple,c,b,a]
  exact eq

theorem Write.preserve {m u : Memory} {i v : Nat} (w : Write m i v)
    (same : ∀ j < 3, u (addr i + BitVec.ofNat 64 (8*j)) =
      m (addr i + BitVec.ofNat 64 (8*j))) : Write u i v := by
  refine ⟨m,w.value,?_,same 1 (by decide),same 2 (by decide)⟩
  simpa using same 0 (by decide)

theorem path_counts (a b : Fin 2) :
    (7-b.val) + 8 + (9-a.val) + 8 + (4+a.val+b.val) = 36 ∧
    180-(7-b.val)-8-(9-a.val)-8-(4+a.val+b.val) = 144 := by omega

theorem path_position {j : Nat} (hj : j < 36) :
    144 ≤ 179-j ∧ 179-j < 180 ∧
    0x710e0 - 24*(j+1) = 0x70000 + 24*(179-j) ∧
    (addr (179-j)).toNat = 0x710e0 - 24*(j+1) := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

variable {k : Fin 4} {sig : Sig2752 k} {s t : MachineState} {m : Memory}

def Written (m : Memory) (sig : Sig2752 k) (i : Nat) :=
  Write m i ((fields sig).getD i 0)

structure Writers (m : Memory) (sig : Sig2752 k) : Prop where
  salt : Written m sig 0
  guard : Written m sig 1
  menu : ∀ i, 2 ≤ i → i < 4 → Written m sig i
  deep : ∀ i, 4 ≤ i → i < 48 → Written m sig i
  chains : ∀ i, 48 ≤ i → i < 134 → Written m sig i
  special : ∀ i, 134 ≤ i → i < 144 → Written m sig i
  path : ∀ j < 36, Written m sig (179-j)

theorem Writers.atIndex (a : Writers m sig) (i : Nat) (hi : i < 180) : Written m sig i := by
  by_cases h0 : i = 0
  · exact h0.symm ▸ a.salt
  by_cases h1 : i = 1
  · exact h1.symm ▸ a.guard
  by_cases h2 : i < 4
  · exact a.menu i (by omega) h2
  by_cases h3 : i < 48
  · exact a.deep i (by omega) h3
  by_cases h4 : i < 134
  · exact a.chains i (by omega) h4
  by_cases h5 : i < 144
  · exact a.special i (by omega) h5
  simpa only [show 179-(179-i) = i by omega] using a.path (179-i) (by omega)

theorem Writers.inputs_eq (a : Writers m sig) : inputs m = fields sig := by
  apply List.ext_getElem
  · rw [inputs_length,Wire.fields_length]
  intro i hi hj
  have lt : i < 180 := by rwa [inputs_length] at hi
  have eq := (inputs_get m lt).trans (Write.value (a.atIndex i lt))
  rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at eq

theorem Writers.wire (a : Writers s.mem sig) (encoded : Encoded s t)
    (profile : s.getMem 0x1900 = BitVec.ofNat 64 k.val) :
    readBuffer t 80 2752 = Wire.pack sig :=
  encoded.wire profile a.inputs_eq

#print axioms Write.preserve
#print axioms path_counts
#print axioms path_position
#print axioms Writers.wire
end Alias29.U2752.SignerLog.Reader
