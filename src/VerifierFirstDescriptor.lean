import VerifierCopyEntry

/-! The first 32 bytes at the verifier's descriptor pointer, read from
the actual image by the contest loader. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def ptr := BitVec.ofNat 64 descriptors

/-- The four words consumed by the first divide and extract. -/
structure Descriptor (s : MachineState) : Prop where
  radix : s.getMem ptr = 135
  low : s.getMem (ptr + 8) = 92
  width : s.getMem (ptr + 16) = 121
  modulus : s.getMem (ptr + 24) = 0

private theorem first {s : MachineState} (src : Images.At s base data) :
    Images.At s descriptors (words (fixed 1)) := by
  have head : fieldData = words (fixed 1) ++
      words (((List.range 142).map Nat.succ).flatMap fun j => fixed (j+1)) := by
    unfold fieldData words
    rw [List.range_succ_eq_map (n := 142), List.flatMap_cons, List.flatMap_append]
  have fields : Images.At s (base + (routines ++ rowData).length) fieldData :=
    src.left.left.left.right
  rw [List.length_append, before_size.1, before_size.2.1, head] at fields
  exact fields.left

theorem initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    Descriptor (initialState (submission kg sg image) .verify input) := by
  have src : Images.At (initialState (submission kg sg image) .verify input)
      (dataBase image) data :=
    (loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  have desc := first src
  have read (a : Nat) (v : Word) (al : a % 8 = 0) (ha : a + 8 ≤ 32)
      (bytes : ∀ j : Fin 8, (words (fixed 1))[a+j.val]? = some (v.extractLsb' (8*j.val) 8)) :
      (initialState (submission kg sg image) .verify input).getMem
        (BitVec.ofNat 64 (descriptors+a)) = v := by
    apply Images.word64
    · unfold descriptors base; omega
    · unfold descriptors base; omega
    intro j hj
    have off : a+j < (words (fixed 1)).length := by
      rw [words_size]; change _ < 32; omega
    rw [Nat.add_assoc, desc _ off]
    exact Option.some.inj ((List.getElem?_eq_getElem off).symm.trans (bytes ⟨j,hj⟩))
  exact ⟨read 0 135 rfl (by decide) (by decide +kernel),
    read 8 92 rfl (by decide) (by decide +kernel),
    read 16 121 rfl (by decide) (by decide +kernel),
    read 24 0 rfl (by decide) (by decide +kernel)⟩

theorem Descriptor.keep {s t : MachineState} (d : Descriptor s)
    (same : ∀ p : Word, descriptors ≤ p.toNat → p.toNat < descriptors + 32 →
      t.getMem p = s.getMem p) : Descriptor t :=
  ⟨(same _ (by decide) (by decide)).trans d.radix,
    (same _ (by decide) (by decide)).trans d.low,
    (same _ (by decide) (by decide)).trans d.width,
    (same _ (by decide) (by decide)).trans d.modulus⟩

end Alias29.U2752.Verifier.FirstDivide
