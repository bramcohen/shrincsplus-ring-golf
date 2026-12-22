import Uniform2754ChainLateProofDpDirectCompact
import Uniform2754ChainLateProofSatBatchRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Uniform2754.DirectKernel _root_.Alias29.Radix
open scoped Classical

theorem totalSlots (bits m cap : ℕ) (L : List Packed.Pair)
    (small : 2*cap * Packed.value L 1 1 < 2^bits) :
    2*cap * (∑ j : Fin (m*m), unpack (2^bits)
      (Packed.value L ((2^bits)^(m+1)) ((2^bits)^m)) j.val) < 2^bits := by
  by_cases z : cap = 0
  · subst cap; simp
  have p (s t : ℕ) : Packed.value L s t = countPoint L.get s t := (Packed.point L s t).symm
  rw [p] at small ⊢
  have sz : countPoint L.get 1 1 < 2^bits :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*cap)) small
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) small
  have tot : countPoint L.get 1 1 = ∑ q, ticks L.get q := by
    simpa only [pack,one_pow,mul_one] using (packPoint L.get 1 0 0).symm
  simp only [pointCoeff L.get (2^bits) (m+1) m sz,atDegree,sum_filter]
  rw [tot,sum_comm]
  apply sum_le_sum
  intro q _
  by_cases e : addressAt (m+1) m q < m*m
  · let j : Fin (m*m) := ⟨_,e⟩
    rw [sum_eq_single j]
    · exact le_of_eq (if_pos rfl)
    · intro i _ ne
      exact if_neg fun h => ne (Fin.ext h.symm)
    simp
  exact le_of_eq_of_le (sum_eq_zero (fun i _ => if_neg (by omega))) (Nat.zero_le _)

/-- With a shared continuation vector, one masked product verifies all rows.
Only the chosen row needs a proof relating its continuation to the split data. -/
theorem compactGroupUpper {G : ℕ} (bits top u b n k cut unit : ℕ)
    (L : Fin G → List Packed.Pair) (f : ℕ → ℕ → ℕ) (H : Fin G → ℕ → ℕ → ℕ)
    (W : Fin G → ℕ) {z : ℕ} (g : Fin G)
    (size : (L g).length ≤ n) (hk : k+top ≤ n) (lo : top < min (n+1) cut)
    {cap : ℕ} (hv : ∀ d < top+1, ∀ e < top+1,
      _root_.Uniform2754.DirectKernel.scaled (den u b) (16*radix b) top f d e ≤ cap)
    (small : ∀ j, 2*cap * Packed.value (L j) 1 1 < 2^bits)
    (skip : ∀ d < min (n+1) cut, top < d → ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt (L g).get n (Packed.base (L g)) d e = 0)
    (bound : ∀ d ≤ top, ∀ e ≤ d,
      _root_.Uniform2754.DirectKernel.weightAt (L g).get n (Packed.base (L g)) d e ≠ 0 → H g e (d-e) ≤ f d e * unit)
    (cache : ∀ j, W j = Packed.value (L j) ((2^bits)^(top+2)) ((2^bits)^(top+1)) %
      (2^bits)^((top+1)*(top+1)))
    (checked : _root_.Uniform2754.DirectKernel.grab bits ((top+1)*(top+1)) G
      (_root_.Uniform2754.DirectKernel.collect bits top (den u b) (16*radix b) f * _root_.Uniform2754.DirectKernel.rowData bits ((top+1)*(top+1)) W) = z) :
    compact u b n k (L g) cut (H g) ≤
    (den u b)^(n-top) * (16*radix b)^(n-k-top) *
      _root_.Uniform2754.DirectKernel.slice (bits*((top+1)*(top+1))) g.val z * unit := by
  let x := fun p : Fin (top+1) × Fin (top+1) =>
    _root_.Uniform2754.DirectKernel.scaled (den u b) (16*radix b) top f p.1.val p.2.val
  let V := fun j => Packed.value (L j) ((2^bits)^(top+2)) ((2^bits)^(top+1))
  have hl : 0 < (top+1)*(top+1) := by positivity
  have dig := _root_.Uniform2754.DirectKernel.batchRead bits x _root_.Uniform2754.DirectKernel.reverseSlot V W hl (fun _ => by unfold _root_.Uniform2754.DirectKernel.reverseSlot;omega)
    _root_.Uniform2754.DirectKernel.reverseUnique (fun p => hv _ p.1.isLt _ p.2.isLt)
    (fun j => totalSlots bits (top+1) cap (L j) (small j)) cache checked g
  rw [dig]
  exact compactUpper bits top u b n k cut unit _ f _ size hk lo hv
    (by have e := small g; rw [Nat.mul_assoc] at e; omega) skip bound

#print axioms compactGroupUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
