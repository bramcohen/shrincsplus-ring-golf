import Alias29SrContext
import Alias29TreeCommon

namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 4800
set_option maxHeartbeats 180000

theorem packedLimb (a i j : Nat) (hj : j < 8) :
    BitVec.ofNat 8 (a >>> (8*(8*i+j))) =
      (BitVec.ofNat 64 (a >>> (64*i))).extractLsb' (8*j) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,
    show 8*(8*i+j)=64*i+8*j by omega,Nat.shiftRight_add]
  generalize a >>> (64*i) = x
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,←Nat.mod_mul_right_div_self,
     ←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show 2^(8*j)*2^8 ∣ 2^64 by
       rw [←pow_add];exact Nat.pow_dvd_pow _ (by omega))]

theorem page {s : MachineState} {b a k : Nat} (hb : b%8 = 0) (hB : b+640 < 2^64)
    (h : At s b (((unpack 8 4480 a).drop (640*k)).take 640)) (hk : k < 7)
    (eq : msWords = unpack 64 560 a) :
    MsTabAt s (BitVec.ofNat 64 b) k := by
  intro i hi
  rw [eq,←BitVec.ofNat_add,getD_elem _ _ (by rw [unpack_len];omega)]
  refine word64 _ _ _ (by omega) (by omega) ?_
  intro j hj
  have hj' : 8*i+j < (((unpack 8 4480 a).drop (640*k)).take 640).length := by
    rw [List.length_take,List.length_drop,unpack_len];omega
  rw [Nat.add_assoc,h _ hj',List.getElem_take,List.getElem_drop]
  simp only [unpack,List.getElem_ofFn]
  rw [show 640*k+(8*i+j)=8*(80*k+i)+j by omega]
  exact packedLimb _ _ _ hj

theorem pageAt {s : MachineState} {b k : Nat} (hb : b%8 = 0) (hB : b+640 < 2^64)
    (h : At s b ((ms.drop (640*k)).take 640)) (hk : k < 7) :
    MsTabAt s (BitVec.ofNat 64 b) k :=
  page hb hB h hk (by decide +kernel)

theorem topPage {s : MachineState} {m : Alias29.Images.Tree.Mode}
    (h : At s m.profilePtr Alias29.Images.Tree.profile) :
    MsTabAt s (BitVec.ofNat 64 m.profilePtr) 3 :=
  pageAt (by cases m <;> decide) (by cases m <;> decide) h (by decide)

#print axioms topPage
end Alias29.Images.FieldTree.Sr
