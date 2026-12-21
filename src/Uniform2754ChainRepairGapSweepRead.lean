import Uniform2754ChainRepairGapSweepData
import Uniform2754ChainRepairGapSweepProof
namespace Uniform2754.Packet.Sweep
open Tape
noncomputable section

theorem allWeights {M : ℕ} {w : List ℕ}
    (h : (w.all fun x => decide (x ≤ M)) = true) : ∀ j, takeAt 0 w j ≤ M := by
  induction w with
  | nil => intro j; exact Nat.zero_le _
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro (_|j)
    · exact h.1
    · exact ih h.2 j

theorem collected {a : Grid} {t : Spec} {w ds : List ℕ} {n data s d : ℕ}
    (e : extract a t.bits t.stride t.degree w n data ds = true)
    (hs : s ≤ n) (hd : d ∈ ds) :
    Small.Packed.limb t.base (packet a t.bits t.stride t.degree w) (s+t.stride*d) ≤
      cell data s d * 2^(if d=1 then 48 else 0) := by
  have row := List.all_eq_true.mp e s (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  have k := of_decide_eq_true (List.all_eq_true.mp row d hd)
  simpa only [Small.Packed.limb,Spec.base,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,one_mul,pow_mul] using k

#print axioms collected
end
end Uniform2754.Packet.Sweep
