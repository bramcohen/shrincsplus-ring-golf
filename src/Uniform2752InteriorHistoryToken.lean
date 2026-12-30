import Uniform2752InteriorHistoryPolynomial

/-! One of sixteen four-turn words keeps an entering token.
An arrival on local day i has 2^(i+1) irrelevant bits. -/
namespace Uniform2752InteriorBandCore
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def stays (t : ℕ) (r : Fin 16) : Bool := decide (r.val < t)

theorem branch_counts : ∀ t : Fin 17,
    (∑ r : Fin 16, if stays t.val r then 0 else (1 : ℕ)) = 16-t.val ∧
    (∑ r : Fin 16, if stays t.val r then (1 : ℕ) else 0) = t.val := by
  decide +kernel

variable {X : Type} [Fintype X] {v : List ℕ} {count mass : X → ℕ}

theorem Profile.entering (old : Profile v count mass) :
    Profile (step v 15 1) (fun p : X × Fin 16 => count p.1 + (stays 1 p.2).toNat)
      (fun p => mass p.1 * 1) :=
  old.extend (stays 1) (fun _ => 1) (branch_counts 1).1 (branch_counts 1).2

def keep (i : Fin 4) : Fin 17 := ⟨2*2^i.val,by
  have small : 2^i.val ≤ 8 := Nat.pow_le_pow_right (by decide) (show i.val ≤ 3 by omega)
  omega⟩

theorem Profile.forced (old : Profile v count mass) (i : Fin 4) :
    Profile (step v (16-2*2^i.val) (2*2^i.val))
      (fun p : X × Fin 16 => count p.1 + (stays (keep i).val p.2).toNat)
      (fun p => mass p.1 * 1) :=
  old.extend (stays (keep i).val) (fun _ => 1) (branch_counts (keep i)).1 (branch_counts (keep i)).2

theorem Profile.extra (old : Profile v count mass) (S : Finset (Fin 4)) :
    Profile (step v (∑ i : ↥S, 16-(keep i.val).val) (∑ i : ↥S, (keep i.val).val))
      (fun p : X × (↥S × Fin 16) => count p.1 + (stays (keep p.2.1.val).val p.2.2).toNat)
      (fun p => mass p.1 * 1) := by
  refine old.extend (fun p : ↥S × Fin 16 => stays (keep p.1.val).val p.2)
    (fun _ => 1) ?_ ?_
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (branch_counts (keep i.val)).1
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => (branch_counts (keep i.val)).2

#print axioms branch_counts
#print axioms Profile.entering
#print axioms Profile.forced
#print axioms Profile.extra
end
end Uniform2752InteriorBandCore
