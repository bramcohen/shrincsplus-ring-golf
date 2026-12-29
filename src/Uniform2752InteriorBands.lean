import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat

/-! Frozen exit bands. A plan assigns a menu digit to each width, load,
branch and first date. The final cap is always the load itself. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset
set_option autoImplicit false

abbrev Plan := Fin 3 → ℕ → Bool → ℕ → Fin 6

def menu : Fin 6 → List ℕ
  | 0 => []
  | 1 => [4]
  | 2 => [2, 6]
  | 3 => [1, 3, 7]
  | 4 => [1, 2, 4, 8]
  | 5 => [1, 2, 3, 6, 12]

def caps (q : ℕ) (d : Fin 6) : List ℕ :=
  ((menu d).filter (· < q)) ++ [q]

def dates (k : Fin 3) (triple : Bool) : Finset ℕ :=
  Ico (if triple then 5 - k.val else 1) 28

def cases (plan : Plan) (k : Fin 3) (q : ℕ) : Finset (Bool × ℕ × ℕ) :=
  univ.biUnion fun t : Bool => (dates k t).biUnion fun j =>
    (caps q (plan k q t j)).toFinset.image fun e => (t, e, j)

theorem mem_cases {plan : Plan} {k : Fin 3} {q e j : ℕ} {t : Bool} :
    (t,e,j) ∈ cases plan k q ↔ j ∈ dates k t ∧ e ∈ caps q (plan k q t j) := by
  cases t <;> simp [cases]

/-- The largest earlier cap, or zero at the first band. -/
def prev (q : ℕ) (d : Fin 6) (e : ℕ) : ℕ :=
  ((caps q d).toFinset.filter (· < e)).sup id

theorem first_cover (q : ℕ) (d : Fin 6) {m : ℕ} (hm : 0 < m) (hq : m ≤ q) :
    ∃ e ∈ caps q d, prev q d e < m ∧ m ≤ e := by
  let S := (caps q d).toFinset.filter (m ≤ ·)
  have ne : S.Nonempty := ⟨q,mem_filter.mpr ⟨by simp [caps],hq⟩⟩
  have he := mem_filter.mp (S.min'_mem ne)
  refine ⟨S.min' ne,List.mem_toFinset.mp he.1,?_,he.2⟩
  rw [prev, Finset.sup_lt_iff hm]
  intro f hf
  obtain ⟨mem,lt⟩ := mem_filter.mp hf
  exact lt_of_not_ge fun h => (not_le_of_gt lt) (S.min'_le f (mem_filter.mpr ⟨mem,h⟩))

#print axioms mem_cases
#print axioms first_cover
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
