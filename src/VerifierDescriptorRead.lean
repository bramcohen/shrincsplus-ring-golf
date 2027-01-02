import VerifierFirstDescriptor

/-! Read the little-endian words of any fixed-size row in the
verifier's image data. The byte-to-word argument is independent of
the contents and length of the two descriptor tables. -/
namespace Alias29.U2752.Verifier.Descriptors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s : MachineState} {a n m i : Nat}

/-- Each source word contributes eight bytes, including leading zeros. -/
private theorem little_read {x : Nat} (h : Images.At s a (little x))
    (aligned : a % 8 = 0) (bound : a + 8 < 2^64) :
    s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 x := by
  apply Images.word64 _ _ _ aligned bound
  intro j hj
  rw [h j (by rw [little, Images.unpack_len]; exact hj)]
  simp only [little, Images.unpack, List.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have inside : 8*j + k < 64 := by omega
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', Nat.testBit_shiftRight,
    inside, decide_true, Bool.true_and]

theorem word_read {xs : List Nat} (h : Images.At s a (words xs)) (hi : i < xs.length)
    (aligned : a % 8 = 0) (bound : a + 8*xs.length < 2^64) :
    s.getMem (BitVec.ofNat 64 (a + 8*i)) = BitVec.ofNat 64 (xs.getD i 0) := by
  have split : words xs =
      words (xs.take i) ++ (little xs[i] ++ words (xs.drop (i+1))) := by
    conv => lhs; rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi]
    rw [words, List.flatMap_append, List.flatMap_cons]
    rfl
  rw [split] at h
  have v := h.right.left
  rw [words_size, List.length_take, Nat.min_eq_left hi.le] at v
  rw [List.getD_eq_getElem _ _ hi]
  exact little_read v (by omega) (by omega)

private theorem prefix_length {f : Nat → List Nat}
    (width : ∀ j : Fin n, (f j.val).length = m)
    (hi : i ≤ n) : ((List.range i).flatMap f).length = m*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
      List.flatMap_singleton, width ⟨i,hi⟩, Nat.mul_succ]

theorem row {f : Nat → List Nat} (h : Images.At s a (words ((List.range n).flatMap f)))
    (width : ∀ j : Fin n, (f j.val).length = m) (j : Fin n) :
    Images.At s (a + 8*(m*j.val)) (words (f j.val)) := by
  have lt : j.val < (List.range n).length := by rw [List.length_range]; exact j.isLt
  have split : words ((List.range n).flatMap f) =
      words (((List.range n).take j.val).flatMap f) ++
      (words (f j.val) ++ words (((List.range n).drop (j.val+1)).flatMap f)) := by
    conv => lhs; rw [← List.take_append_drop j.val (List.range n), List.drop_eq_getElem_cons lt,
      List.getElem_range lt]
    simp only [words, List.flatMap_append, List.flatMap_cons]
  rw [split] at h
  have data := h.right.left
  rw [words_size, List.take_range, Nat.min_eq_left j.isLt.le,
    prefix_length width j.isLt.le] at data
  exact data

end Alias29.U2752.Verifier.Descriptors
