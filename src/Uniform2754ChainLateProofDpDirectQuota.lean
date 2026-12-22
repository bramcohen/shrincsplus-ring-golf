import Uniform2754ChainLateProofDpDirectPrice
namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
open Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1800000
variable {H : Type} [Fintype H] [DecidableEq H]
def capacity (ρ : H → Bool → ℕ) (a : Bool) := (univ.filter fun j => ρ j a ≠ 0).card

omit [DecidableEq H] in
theorem fits {ρ : H → Bool → ℕ} {p : Pick H} (good : ticks ρ p ≠ 0) (a : Bool) :
    load p a ≤ capacity ρ a := by
  apply card_le_card
  intro j hj
  have eq := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro h
  apply good
  exact prod_eq_zero (mem_univ j) (by rw [eq,multipliers,h])

theorem region {ρ : H → Bool → ℕ} {d e : ℕ}
    (ok : (∑ p : Pick H, if load p false + load p true = d ∧ load p false = e
      then ticks ρ p else 0) ≠ 0) :
    e ≤ capacity ρ false ∧ d-e ≤ capacity ρ true := by
  by_contra bad
  apply ok
  refine sum_eq_zero fun p _ => ?_
  split
  · rename_i h
    by_contra ne
    have := fits ne false
    have := fits ne true
    omega
  rfl

omit [DecidableEq H] in
theorem countCapacity (ρ : H → Bool → ℕ) (a : Bool) :
    capacity ρ a = ∑ j, if ρ j a = 0 then 0 else 1 := by
  rw [capacity, Finset.card_eq_sum_ones,sum_filter]
  simp only [ne_eq,ite_not]

def quota (L : List (Bool → ℕ)) (a : Bool) :=
  (L.map (fun r => if r a = 0 then 0 else 1)).sum

theorem quota_eq (L : List (Bool → ℕ)) (a : Bool) :
    quota L a = capacity L.get a := by
  rw [countCapacity,quota]
  conv_lhs => arg 1;arg 2;rw [←List.ofFn_get L]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

/-- Nonzero terms cannot use more early or late choices than the schedule provides. -/
theorem weightRegion (L : List (Bool → ℕ)) {n R d e : ℕ}
    (size : L.length ≤ n) (base : countPoint L.get 1 1 < R)
    (hd : d ≤ n) (he : e ≤ d) (nz : weightAt L.get n R d e ≠ 0) :
    d ≤ L.length ∧ e ≤ quota L false ∧ d-e ≤ quota L true := by
  have size' : Fintype.card (Fin L.length) ≤ n := by simpa using size
  constructor
  · by_contra! h
    exact nz (aboveLength L.get n R d e size' base hd he (by simpa using h))
  rw [quota_eq,quota_eq]
  rw [weightAt,singleBand L.get size' base hd he] at nz
  exact region nz

theorem skipBeyond (L : List (Bool → ℕ)) {n R top stop : ℕ}
    (size : L.length ≤ n) (base : countPoint L.get 1 1 < R)
    (lim : stop ≤ top+1 ∨ L.length ≤ top ∨ quota L false + quota L true ≤ top)
    (d : ℕ) (hd : d < min (n+1) stop) (large : top < d) (e : ℕ) (he : e ≤ d) :
    weightAt L.get n R d e = 0 := by
  by_contra nz
  have := weightRegion L size base (by omega : d ≤ n) he nz
  omega

#print axioms weightRegion
#print axioms skipBeyond
end
end Uniform2754.DirectKernel
