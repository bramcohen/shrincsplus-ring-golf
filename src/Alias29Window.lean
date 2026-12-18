import Alias29Fetch
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def slice (a offset length : Nat) := (a >>> (32*offset)) % 2^(32*length)

theorem window_eq (a o n : Nat) : window a o n = unpack 32 n (slice a o n) := by
  apply List.ext_getElem
  · exact (List.length_ofFn).trans (unpack_len ..).symm
  · intro i h _
    rw [show (window a o n).length = n from List.length_ofFn] at h
    simp only [window,unpack,List.getElem_ofFn]
    apply BitVec.eq_of_toNat_eq
    rw [slice, BitVec.toNat_ofNat, BitVec.toNat_ofNat,Nat.mul_add,Nat.shiftRight_add]
    generalize (a >>> (32*o)) = x
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,←Nat.mod_mul_right_div_self,
       ←Nat.mod_mul_right_div_self]
    rw [Nat.mod_mod_of_dvd _ (show 2^(32*i)*2^32 ∣ 2^(32*n) by
       rw [←pow_add];exact Nat.pow_dvd_pow _ (by omega))]

theorem sectionAt (im : Image) (pc : Word) (a count o n data : Nat)
    (hc : im.code = unpack 32 count a) (hp : pc.toNat = 4096 + 4 * o)
    (hn : o+n ≤ count) (hl : 4096 + 4*count < 2^64)
    (hs : slice a o n = data) : CodeAt im pc (unpack 32 n data) := by
  rw [←hs,←window_eq]
  exact codeWindow im pc a count o n hc hp hn hl

theorem CodeAt_sub {im : Image} {pc : Word} {a n : Nat}
    (h : CodeAt im pc (unpack 32 n a)) (o k : Nat) (ho : o+k ≤ n) :
    CodeAt im (pc + BitVec.ofNat 64 (4*o)) (window a o k) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  rw [unpack_len] at h2
  have hw : (window a o k).length = k := List.length_ofFn
  have he : (pc + BitVec.ofNat 64 (4*o)).toNat = pc.toNat + 4*o := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 4*o < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [he,show (pc.toNat + 4*o - 0x1000)/4 = (pc.toNat-0x1000)/4 + o by omega,
    ←List.drop_drop]
  obtain ⟨tail,eq⟩ := h3
  rw [←eq,List.drop_append_of_le_length (show o ≤ (unpack 32 n a).length by rw [unpack_len];omega)]
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  rw [List.prefix_iff_eq_take,hw]
  apply List.ext_getElem
  · rw [hw,List.length_take,List.length_drop,unpack_len]
    omega
  · intro i _ _
    simp only [window,unpack,List.getElem_take,List.getElem_drop,List.getElem_ofFn]
end Alias29.Images
