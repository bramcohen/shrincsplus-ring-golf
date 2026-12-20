import Uniform2754CarrierRankBills

/-! Check the shape of every reachable path using only individual
slot words. The initial count plus seven per slot bounds all indices. -/
namespace Uniform2754.CarrierRawMenu
open CarrierDerivative

def legal (n : ℕ) (f : Slot) :=
  every (fun i => (f i).all fun w => decide (early w ≤ marks w ∧ returned w ≤ marks w)) n

def shaped (n k K : ℕ) (r : Ranked) :=
  decide (k ≤ r.a ∧ K = r.a+r.menu.input.e ∧ r.menu.input.fs.length ≤ 4 ∧
    r.a+7*r.menu.input.fs.length ≤ n) && r.menu.input.fs.all (legal n)

theorem legal_paths (n : ℕ) (fs : List Slot) (a : ℕ)
    (bound : a+7*fs.length ≤ n) (ok : fs.all (legal n) = true)
    (ws : List ℕ) (hw : ws ∈ paths fs a) :
    (indices ws).2.1 ≤ (indices ws).1 ∧ (indices ws).2.2 ≤ (indices ws).1 := by
  induction fs generalizing a ws with
  | nil =>
    simp [paths] at hw
    simp [hw,indices]
  | cons f fs ih =>
    rw [List.length_cons] at bound
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [paths,List.mem_flatMap] at hw
    obtain ⟨w,mem,h⟩ := hw
    obtain ⟨us,hu,rfl⟩ := List.mem_map.mp h
    have hm : marks w < 8 := Nat.mod_lt _ (by decide)
    have hrow := every_true _ ok.1 a (by omega)
    have hp := of_decide_eq_true (List.all_eq_true.mp hrow w mem)
    have hs := ih (a+marks w) (by omega) ok.2 us hu
    simp only [indices,List.map_cons,List.sum_cons] at hs ⊢
    exact ⟨Nat.add_le_add hp.1 hs.1,Nat.add_le_add hp.2 hs.2⟩

theorem shaped_ok {n k K : ℕ} {rs : List Ranked}
    (h : rs.all (shaped n k K) = true) (r : Ranked) (hr : r ∈ rs) :
    k ≤ r.a ∧ K = r.a+r.menu.input.e ∧ r.menu.input.fs.length ≤ 4 ∧
    ∀ ws ∈ paths r.menu.input.fs r.a, (indices ws).2.1 ≤ (indices ws).1 ∧
      (indices ws).2.2 ≤ (indices ws).1 := by
  have h' := List.all_eq_true.mp h r hr
  rw [shaped,Bool.and_eq_true,decide_eq_true_eq] at h'
  obtain ⟨⟨hk,hK,len,bound⟩,ok⟩ := h'
  exact ⟨hk,hK,len,legal_paths n _ _ bound ok⟩

#print axioms shaped_ok
end Uniform2754.CarrierRawMenu
