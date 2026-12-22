import Uniform2754ChainLateProofSatCache

namespace Uniform2754.DirectKernel
set_option maxHeartbeats 1500000

/-- The 17-bit profile lists the five rates in order. Bits 0..4 are
the fresh count, 5..9 ordinary late, 10 marked late, 11..15 ordinary
middle, and 16 marked middle. -/
def profile (h f code : Nat) : List (Bool → Nat) :=
  List.replicate ((code >>> 16) % 2) (fun _ => 4*h) ++
    (List.replicate ((code >>> 11) % 32) (fun t => if t then h else 0) ++
    (List.replicate ((code >>> 10) % 2) (fun t => if t then h else 4*h) ++
    (List.replicate ((code >>> 5) % 32) (fun _ => h) ++
    (List.replicate (code % 32) (fun _ => f) ++ []))))

def profileWeight (bits m h f code : Nat) :=
  let cold := pushCopies bits m f f (code % 32) 1
  let tail := pushCopies bits m h h ((code >>> 5) % 32) cold
  let tail' := pushCopies bits m (4*h) h ((code >>> 10) % 2) tail
  let mid := pushCopies bits m 0 h ((code >>> 11) % 32) tail'
  pushCopies bits m (4*h) (4*h) ((code >>> 16) % 2) mid

theorem profile_eq (bits m h f code : Nat) (hb : 0 < bits) (hm : 0 < m) :
    weights bits m (profile h f code) = profileWeight bits m h f code := by
  have e : weights bits m [] = 1 := by
    rw [weights,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by positivity))
  unfold profile
  rw [weights_replicate,weights_replicate,weights_replicate,weights_replicate,weights_replicate,e]
  rfl

#print axioms profile_eq
end Uniform2754.DirectKernel
