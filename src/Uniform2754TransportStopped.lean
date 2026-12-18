import Uniform2754TransportPrefix
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section

/-- The state may contain previous calls and queue data. None stops the
execution, whether through acceptance, refusal or failure. -/
structure Machine (K S : Type) where
  next : S → Option K
  advance : S → Answer → S

namespace Machine
variable {K S : Type} (c : Machine K S)

def log (a : K → Answer) : ℕ → S → List (K × Answer)
  | 0,_ => []
  | n+1,s => match c.next s with
    | none => []
    | some k => (k,a k) :: log a n (c.advance s (a k))

def used (a : K → Answer) (n : ℕ) (s : S) := ((c.log a n s).map Prod.fst).toFinset

theorem replay (a b : K → Answer) (n : ℕ) (s : S) :
    c.log a n s = c.log b n s ↔ ∀ k ∈ c.used a n s, a k = b k := by
  unfold used
  induction n generalizing s with
  | zero => simp [log]
  | succ n ih =>
    cases h : c.next s with
    | none => simp [log,h]
    | some k =>
      by_cases e : a k = b k
      · simp [log,h,← e,ih]
      · simp [log,h,e]

variable [Fintype K]
def histories (a : K → Answer) (n : ℕ) (s : S) :=
  univ.filter (fun b : K → Answer => c.log a n s = c.log b n s)

theorem count (a : K → Answer) (n : ℕ) (s : S) :
    (c.histories a n s).card = (2^256 : ℕ) ^ (Fintype.card K - (c.used a n s).card) := by
  have e : c.histories a n s = Fintype.piFinset
      (fun k => if k ∈ c.used a n s then {a k} else (univ : Finset Answer)) := by
    ext b
    simp only [histories,mem_filter,mem_univ,true_and,replay,Fintype.mem_piFinset]
    constructor
    · intro h k
      split
      · exact mem_singleton.mpr (h k (by assumption)).symm
      · exact mem_univ _
    · intro h k hk
      simpa [hk,eq_comm] using h k
  rw [e,Fintype.card_piFinset]
  rw [← prod_sdiff (subset_univ (c.used a n s))]
  rw [prod_eq_one (s:=c.used a n s) (by intro k hk; simp [hk]),mul_one]
  calc
    _ = ∏ _k ∈ univ \ c.used a n s, (2^256 : ℕ) := by
      apply prod_congr rfl
      intro k hk
      simp [(mem_sdiff.mp hk).2,Answer]
    _ = _ := by rw [prod_const,card_sdiff_of_subset (subset_univ _),card_univ]

#print axioms count
end Machine
end
end Uniform2754.Menu.Transport
