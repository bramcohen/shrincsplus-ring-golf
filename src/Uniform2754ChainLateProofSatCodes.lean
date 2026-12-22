import Uniform2754ChainLateProofSatBatchRead
import Uniform2754ChainLateProofSatProfile
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- A group is described by a single word containing an unsigned
17-bit rate profile for each row, starting with row zero. -/
def packCodes (bits m h f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v =>
    profileWeight bits m h f (v % 131072) +
      (packCodes bits m h f n (v >>> 17) <<< (bits*(m*m)))

theorem packCodes_eq (bits m h f G v : ℕ) :
    packCodes bits m h f G v = rowData bits (m*m)
      (fun g : Fin G => profileWeight bits m h f (slice 17 g.val v)) := by
  induction G generalizing v with
  | zero => simp [packCodes,rowData]
  | succ G ih =>
    rw [packCodes,ih,Nat.shiftLeft_eq,rowData,rowData,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    congr 1
    · simp only [slice,mul_zero,Nat.shiftRight_zero,Nat.and_two_pow_sub_one_eq_mod]
    rw [sum_mul]
    apply sum_congr rfl
    intro g _
    simp only [slice,←Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm 17 (17*g.val),
      pow_succ, Nat.mul_assoc]

def profileMass (h f code : ℕ) :=
  (1+8*h)^((code >>> 16) % 2) *
  ((1+h)^((code >>> 11) % 32) *
  ((1+5*h)^((code >>> 10) % 2) *
  ((1+2*h)^((code >>> 5) % 32) * (1+2*f)^(code % 32))))

theorem profileMass_eq (h f code : ℕ) : profileMass h f code =
    ((profile h f code).map (fun r => 1+r false*1+r true*1)).prod := by
  simp only [profile,profileMass,List.map_append,List.map_replicate,List.map_nil,
    List.prod_append,List.prod_replicate,List.prod_nil,mul_one,Bool.false_eq_true,
    if_false,if_true,add_zero]
  rw [show 1+4*h+4*h=1+8*h by omega,show 1+4*h+h=1+5*h by omega,
    show 1+h+h=1+2*h by omega,show 1+f+f=1+2*f by omega]

#print axioms packCodes_eq
#print axioms profileMass_eq
end Uniform2754.DirectKernel
