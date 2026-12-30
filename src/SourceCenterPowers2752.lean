import SourceCenterCut2752

/-! SourceCenterPowers2752.md. -/
namespace Uniform2754.ChainRimPack
open Finset
open _root_.Alias29.Radix (encode extract field)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 65536

def Row.centerWords (a : Row) (l t : ℕ) :=
  centerGrow (28-t) a.mid.digits
    (centerGrow 28 a.right.digits (centerSeed a.left.digits 29) t) l

private theorem fit_one (a : Row) (ha : a.size ≤ 620000) {k l t : ℕ}
    (h : k+l+t ≤ 28) : a.slice k l t < centerBase :=
  (center_slice_bound a ha h).trans_lt
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2025)).trans_lt center_fit)

theorem centerWords_eq (a : Row) (ha : a.size ≤ 620000) (l t : ℕ) (h : l+t ≤ 28) :
    a.centerWords l t = encode centerBase (28-t-l+1) (fun k => a.slice k l t) := by
  have right : centerGrow 28 a.right.digits (centerSeed a.left.digits 29) t =
      encode centerBase (28-t+1) (fun k => a.slice k 0 t) := by
    refine centerGrow_eq 28 _ _ (fun n k => a.slice k 0 n) ?_ ?_ ?_ t (by omega)
    · simp [Row.slice, centerSeed_eq]
    · intro n k
      simp only [Row.slice,pow_succ,Nat.mul_assoc]
    · intro n k hnk
      exact fit_one a ha (by omega)
  refine centerGrow_eq (28-t) _ _ (fun n k => a.slice k n t) right ?_ ?_ l (by omega)
  · intro n k
    rw [Row.slice,Row.slice,pow_succ]
    ac_rfl
  · intro n k hnk
    exact fit_one a ha (by omega)

variable {I : Type} [Fintype I]

theorem centerWords_sum (r : I → Row) (w : I → ℕ) (fit : ∀ i, (r i).size ≤ 620000)
    (l t : ℕ) (h : l+t ≤ 28) :
    (∑ i, w i * (r i).centerWords l t) =
      encode centerBase (28-t-l+1) (fun k => ∑ i, w i * (r i).slice k l t) := by
  have e (i : I) := centerWords_eq (r i) (fit i) l t h
  simp only [e,encode,Finset.mul_sum,Finset.sum_mul,Nat.mul_assoc]
  rw [Finset.sum_comm]

theorem centerWords_extract (r : I → Row) (w : I → ℕ)
    (fit : ∀ i, (r i).size ≤ 620000) (pop : (∑ i, w i) ≤ 2025)
    {k l t : ℕ} (h : k+l+t ≤ 28) :
    Uniform2754.Small.Packed.limb centerBase (∑ i, w i * (r i).centerWords l t) k =
      ∑ i, w i * (r i).slice k l t := by
  rw [Uniform2754.Small.Packed.limb,← field,centerWords_sum r w fit l t (by omega)]
  refine extract _ (by unfold centerBase scale; decide) _ _ ?_ _ (by omega)
  intro j hj
  apply Nat.lt_of_le_of_lt _ center_fit
  calc
    _ ≤ ∑ i, w i * (620000*scale)^28 :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (center_slice_bound (r i) (fit i) (by omega))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ pop

theorem centerWords_read (r : I → Row) (w : I → ℕ)
    (fit : ∀ i, (r i).size ≤ 620000) (pop : (∑ i, w i) ≤ 2025)
    {q k l t j : ℕ} (hq : q ≤ 28) (h : k+l+t = q) (hj : j ≤ q) :
    Uniform2754.Small.Packed.limb scale
      (Uniform2754.Small.Packed.limb centerBase (∑ i, w i * (r i).centerWords l t) k) j *
        (q.choose t * (q-t).choose l) =
      Uniform2754.Small.Packed.limb scale (∑ i, w i * (r i).number q) (j+cell q l t) := by
  rw [centerWords_extract r w fit pop (by omega : k+l+t ≤ 28)]
  exact slice_eq r w fit pop hq h hj

#print axioms Row.centerWords
#print axioms fit_one
#print axioms centerWords_eq
#print axioms centerWords_sum
#print axioms centerWords_extract
#print axioms centerWords_read
end Uniform2754.ChainRimPack
