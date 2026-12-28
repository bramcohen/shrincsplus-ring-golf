import Uniform2754ChainLateProofDpDirectGrid
import Uniform2754ChainPrefixProofTriangle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset _root_.Alias29.Radix _root_.Uniform2754.DirectKernel Paths
noncomputable section
set_option maxHeartbeats 2400000

/-- The second contraction uses one digit of the product of two packed
vectors. The gains run backwards, the weights forwards. -/
def cachedDot (bits d weights gains : ℕ) : ℕ :=
  _root_.Uniform2754.DirectKernel.slice bits d (weights * gains)

def forward (bits d : ℕ) (W : ℕ → ℕ) :=
  pack (2^bits) (fun j : Fin (d+1) => W j.val) Fin.val

def backward (bits d : ℕ) (G : ℕ → ℕ) :=
  pack (2^bits) (fun j : Fin (d+1) => G j.val) (fun j => d-j.val)

theorem cachedDot_eq (bits d cap : ℕ) (W G : ℕ → ℕ)
    (bound : ∀ e ≤ d, G e ≤ cap)
    (room : cap * (∑ e ∈ range (d+1), W e) < 2^bits) :
    cachedDot bits d (forward bits d W) (backward bits d G) =
      ∑ e ∈ range (d+1), W e * G e := by
  have inj : Function.Injective (fun j : Fin (d+1) => d-j.val) := by
    intro a b h
    dsimp only at h
    apply Fin.ext
    omega
  have small : cap * (∑ j : Fin (d+1), W j.val) < 2^bits := by
    rw [Fin.sum_univ_eq_sum_range W]
    exact room
  rw [cachedDot, _root_.Uniform2754.DirectKernel.slice_eq, Nat.mul_comm, backward, forward,
    recoverCross _ _ _ _ _ inj (fun i => bound i.val (by omega)) small]
  rw [← Fin.sum_univ_eq_sum_range (fun e => W e * G e)]
  refine sum_congr rfl fun j _ => ?_
  have key (i : Fin (d+1)) : d-i.val+j.val = d ↔ i = j := by
    rw [Fin.ext_iff]
    omega
  simp only [key, sum_ite_eq', mem_univ, if_true, Nat.mul_comm]

/-- A weight of zero imposes no requirement on the cached gain. -/
theorem batchRow_le_cached (b n k d D R Z bits cap unit : ℕ) (H : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ)
    (bound : ∀ e ≤ d, G e ≤ cap)
    (room : cap * (∑ e ∈ range (d+1), unpack R Z (slot n d e)) < 2^bits)
    (gain : ∀ e ≤ d, unpack R Z (slot n d e) ≠ 0 → H e (d-e) ≤ G e * unit) :
    batchRow n D R Z (Packed.bump b n k H) d ≤
      D^(n-d) * (16*radix b)^(n-(k+d)) *
      cachedDot bits d (forward bits d (fun e => unpack R Z (slot n d e)))
        (backward bits d G) * unit := by
  rw [cachedDot_eq bits d cap _ _ bound room, batchRow, mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun e he => ?_
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  by_cases hz : unpack R Z (slot n d e) = 0
  · simp [hz]
  rw [Packed.bump, Nat.add_assoc k, Nat.add_sub_of_le ed]
  calc
    _ ≤ D^(n-d) * (unpack R Z (slot n d e) * ((16*radix b)^(n-(k+d)) * (G e * unit))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (gain e ed hz)))
    _ = _ := by ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
