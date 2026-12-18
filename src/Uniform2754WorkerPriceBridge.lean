import Uniform2754WorkerPriceTableAll

namespace Uniform2754.PriceBridge
open PriceTable

def lookup (k : Fin 3) (n j : ℕ) : Option Row :=
  rows.find? fun r => decide (r.idx = k.val ∧ r.q = n ∧ r.t = j+1)

def proj (k : Fin 3) (n j : ℕ) (m : Fin 9) : Prop :=
  ∃ r, lookup k n j = some r ∧ m.val + 3 ∈ r.sizes

def T (k : Fin 3) (n j : ℕ) : ℚ := ((lookup k n j).map Row.target).getD 0
def M (k : Fin 3) (n j a : ℕ) : ℚ := ((lookup k n j).map (fun r => r.moment a)).getD 0

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {r : Row}

theorem lookup_spec (h : lookup k n j = some r) :
    r ∈ rows ∧ r.idx = k.val ∧ r.q = n ∧ r.t = j+1 := by
  unfold lookup at h
  have hp := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hp⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

private theorem restrictions : rows.all (fun a =>
    a.sizes.all fun s => decide (27 ≤ a.t ∧ a.t ≤ 36 ∧ (a.t < 34 ∨ s ≤ 6))) = true := by
  decide +kernel

theorem proj_bounds (h : proj k n j m) :
    26 ≤ j ∧ j < 36 ∧ (j < 33 ∨ m.val ≤ 3) := by
  obtain ⟨a,ha,hm⟩ := h
  obtain ⟨hr,_,_,ht⟩ := lookup_spec ha
  have hb := List.all_eq_true.mp (List.all_eq_true.mp restrictions a hr) (m.val+3) hm
  simp only [decide_eq_true_eq] at hb
  omega

#print axioms proj_bounds
end Uniform2754.PriceBridge
