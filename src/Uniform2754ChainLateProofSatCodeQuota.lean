import Uniform2754ChainLateProofSatPlan

namespace Uniform2754.DirectKernel
set_option maxHeartbeats 1600000

def profileLength (c : ℕ) :=
  ((c >>> 16) % 2) + (((c >>> 11) % 32) + (((c >>> 10) % 2) +
    (((c >>> 5) % 32) + c % 32)))

def profileQuota (f c : ℕ) (a : Bool) :=
  ((c >>> 16) % 2) + ((if a then (c >>> 11) % 32 else 0) +
    (((c >>> 10) % 2) + (((c >>> 5) % 32) + (if f = 0 then 0 else c % 32))))

theorem profile_length (h f c : ℕ) : (profile h f c).length = profileLength c := by
  simp [profile,profileLength]

theorem profile_quota (h f c : ℕ) (a : Bool) :
    quota (profile h f c) a ≤ profileQuota f c a := by
  cases a <;> by_cases hf : f = 0 <;> by_cases hh : h = 0 <;>
    simp [profile,quota,profileQuota,List.map_replicate,List.sum_replicate,hh,hf] <;> omega

#print axioms profile_quota
end Uniform2754.DirectKernel
