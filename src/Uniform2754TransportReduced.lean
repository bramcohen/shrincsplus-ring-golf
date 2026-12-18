import Uniform2754TransportStopped
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section

structure Reduced (K S : Type) where
  next : S → Option K
  advance : S → Label → S

namespace Reduced
variable {K S : Type} [DecidableEq K] (c : Reduced K S)
def log (a : K → Answer) : ℕ → S → List (K × Label)
  | 0,_ => []
  | n+1,s => match c.next s with
    | none => []
    | some k => (k,label (a k)) :: log a n (c.advance s (label (a k)))

def used (a : K → Answer) (n : ℕ) (s : S) := ((c.log a n s).map Prod.fst).toFinset

theorem replay (a b : K → Answer) (n : ℕ) (s : S) :
    c.log a n s = c.log b n s ↔ ∀ k ∈ c.used a n s, label (a k) = label (b k) := by
  unfold used
  induction n generalizing s with
  | zero => simp [log]
  | succ n ih =>
    cases h : c.next s with
    | none => simp [log,h]
    | some k =>
      by_cases e : label (a k) = label (b k)
      · simp [log,h,← e,ih]
      · simp [log,h,e]

variable [Fintype K]
def histories (a : K → Answer) (n : ℕ) (s : S) :=
  univ.filter (fun b : K → Answer => c.log a n s = c.log b n s)

theorem probability (a : K → Answer) (n : ℕ) (s : S) :
    ((c.histories a n s).card : ℚ) / Fintype.card (K → Answer) =
      ∏ k ∈ c.used a n s, mass (label (a k)) := by
  have e : c.histories a n s = Fintype.piFinset
      (fun k => if k ∈ c.used a n s then fiber (label (a k)) else (univ : Finset Answer)) := by
    ext b
    simp only [histories,mem_filter,mem_univ,true_and,replay,Fintype.mem_piFinset]
    constructor
    · intro h k
      split
      · exact mem_filter.mpr ⟨mem_univ _,(h k (by assumption)).symm⟩
      · exact mem_univ _
    · intro h k hk
      simpa [hk,fiber,eq_comm] using h k
  rw [e,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_fun,Nat.cast_pow]
  rw [show (Fintype.card Answer : ℚ) ^ Fintype.card K =
    ∏ _k : K, (Fintype.card Answer : ℚ) by rw [prod_const,card_univ],←prod_div_distrib]
  rw [← prod_sdiff (subset_univ (c.used a n s))]
  rw [prod_eq_one (s:=univ \ c.used a n s) (by
    intro k hk
    simp [(mem_sdiff.mp hk).2,Answer]),one_mul]
  apply prod_congr rfl
  intro k hk
  simp only [if_pos hk,mass,Answer,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

#print axioms probability
end Reduced
end
end Uniform2754.Menu.Transport
