import Uniform2754CallsPackets

/-! Actual ordered private discoveries on the good path. The two zero-bit
joins select exactly the keys whose values were assigned from packets. -/
namespace Uniform2754.Calls.Wire
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2500

def labels {n : ℕ} (v : Fin n → Ans) :=
  (List.finRange n).map (merkleNodeOf ∘ v)

theorem injective_of_clean {n : ℕ} {v : Fin n → Ans} (h : (labels v).Nodup) :
    Function.Injective (merkleNodeOf ∘ v) := by
  rw [labels,←List.ofFn_eq_map,List.nodup_ofFn] at h
  exact h

theorem first_keys {A B : Type} (xs : List A) (f : A → B)
    {m : ℕ} (le : m ≤ xs.length) :
    (xs.map f).take m = (List.finRange m).map fun i => f (xs.get (i.castLE le)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left le]
  intro i hi hj
  simp only [List.getElem_take,List.getElem_map,List.getElem_finRange,List.get_eq_getElem]
  rfl

theorem all_pairs {n m : ℕ} (order : Fin m ↪ (Fin n × Fin n)) (small : n ≤ 2^129)
    (x y : Fin n → Ans) (hx : (labels x).Nodup) (hy : (labels y).Nodup)
    (le : m ≤ (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).length)
    (get : ∀ i, order i =
      (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).get (i.castLE le)) :
    (disc (eqr (rsd 0)) (labels x) (labels y) ((labels x).length + (labels y).length)).take m =
      (List.finRange m).map (tandem order small x y) := by
  have e : eqr (rsd 0) = fun _ _ => true := by
    funext a b
    exact decide_eq_true (@Subsingleton.elim (Fin 1) _ (rsd 0 a) (rsd 0 b))
  rw [e,show (labels x).length + (labels y).length = 2*n by simp [labels,two_mul]]
  unfold labels
  rw [discovered,first_keys _ _ le]
  apply List.map_congr_left
  intro i _
  rw [← get i]
  exact Prod.ext (nodeIndex_clean small x (injective_of_clean hx) _).symm
    (nodeIndex_clean small y (injective_of_clean hy) _).symm

#print axioms all_pairs
end
end Uniform2754.Calls.Wire
