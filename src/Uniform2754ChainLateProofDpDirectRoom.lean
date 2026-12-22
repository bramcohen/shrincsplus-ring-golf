import Uniform2754ChainLateProofDpDirectWire
namespace Uniform2754.DirectKernel
open Finset
set_option maxHeartbeats 1800000

/-- The mask bounds every output, including unused groups. -/
theorem gridCap (bits G L M : ℕ) (v a : ℕ → ℕ → ℕ)
    (e g : ℕ) (he : e < M) (hg : g < G) (hl : 0 < L) :
    slice (bits*L) (e*G+g) (grid bits G L M v a) < 2^bits := by
  have h := Nat.mul_le_mul_right G he
  rw [Nat.succ_mul] at h
  rw [grid,grab_eq _ _ _ _ hl,answersAt _ _ _ _ _ hl (by omega),
    slice,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

/-- Degrees can select different successor groups. -/
def fetch (bits k : ℕ) (groups pick values : ℕ → ℕ) (d e : ℕ) :=
  if e ≤ d ∧ pick d < groups d then
    slice (bits*(4*(k+d+1))) (e*groups d + pick d) (values d)
  else 0

theorem fetchCap (bits top D T k : ℕ) (groups pick : ℕ → ℕ)
    (v a : ℕ → ℕ → ℕ → ℕ) (ht : 0 < D*T) (d e : ℕ) :
    scaled D T top
      (fetch bits k groups pick
        (fun j => grid bits (groups j) (4*(k+j+1)) (j+1) (v j) (a j))) d e ≤
      (D*T)^top * 2^bits := by
  refine Nat.mul_le_mul (Nat.pow_le_pow_right ht (Nat.sub_le _ _)) ?_
  unfold fetch
  split
  · rename_i h
    exact le_of_lt (gridCap _ _ _ _ _ _ _ _ (Nat.lt_succ_of_le h.1) h.2 (by omega))
  exact Nat.zero_le _

theorem assemble_fetch (bits q top D T k : ℕ) (groups pick values : ℕ → ℕ) :
    assemble bits top D T (fetch q k groups pick values) =
      collect bits top D T (fetch q k groups pick values) := by
  apply assemble_eq
  intro d _ e _ h
  simp [fetch,not_le.mpr h]

#print axioms fetchCap
#print axioms assemble_fetch
end Uniform2754.DirectKernel
