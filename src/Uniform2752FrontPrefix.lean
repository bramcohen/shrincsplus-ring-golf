import Uniform2752InteriorBandSieveShortRef

/-! No prefix after the first surviving arc can contribute to the same key. -/
namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef
set_option autoImplicit false

def due (rest : List Nat) : Nat := min 23 (rest.headD 23)

theorem chain_tail {d last prior : Nat} {zero : Bool} {j : Nat} {p : List Nat}
    (hp : j :: p ∈ chains (d+1) last prior zero) :
    last ≤ j ∧ p ∈ chains d (j+1) (childPrior1 last) (zero || age j == 0) := by
  rw [chains, List.mem_cons] at hp
  obtain ⟨x, _, h⟩ := List.mem_flatMap.mp (hp.resolve_left (by simp))
  by_cases hx : ok last prior zero x = true
  · rw [if_pos hx] at h
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact ⟨hx.1.1.1, ht⟩
  · rw [if_neg hx] at h
    exact absurd h List.not_mem_nil

theorem chain_lower (d last prior : Nat) (zero : Bool) (p : List Nat)
    (hp : p ∈ chains d last prior zero) : ∀ x ∈ p, last ≤ x := by
  induction d generalizing last prior zero p with
  | zero =>
    simp only [chains, List.mem_singleton] at hp
    simp [hp]
  | succ d ih =>
    cases p with
    | nil => simp
    | cons j p =>
      obtain ⟨hj, ht⟩ := chain_tail hp
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hj
      · exact Nat.le_trans hj (Nat.le_trans (Nat.le_succ j) (ih _ _ _ _ ht x h))

theorem prefix_due (j : Nat) (p : List Nat) (hj : j ≤ 23)
    (hp : j :: p ∈ shortSets) (r : List Nat × List Nat × Nat)
    (hr : r ∈ deleteRef (j :: p)) : j ≤ due r.1 := by
  have hc : j :: p ∈ chains (4+1) 0 0 false := (List.mem_filter.mp hp).1
  have htail := (chain_tail hc).2
  obtain ⟨chosen, _, rfl⟩ := List.mem_map.mp hr
  change j ≤ due ((j :: p).filter fun x => !chosen.contains x)
  cases he : ((j :: p).filter fun x => !chosen.contains x) with
  | nil => simpa [due] using hj
  | cons x xs =>
    have hx : x ∈ (j :: p).filter (fun y => !chosen.contains y) := by
      rw [he]
      exact List.mem_cons_self
    have hle : j ≤ x := by
      rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ j) (chain_lower _ _ _ _ _ htail x h)
    change j ≤ min 23 x
    omega

#print axioms chain_tail
#print axioms chain_lower
#print axioms prefix_due

end Uniform2752FrontBuckets
