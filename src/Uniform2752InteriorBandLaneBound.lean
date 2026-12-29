import Uniform2752InteriorBandRowEval
import Uniform2752InteriorBandUpperRoot

/-! A row fits in the lane width chosen by pack whenever every
grouped price is bounded by the common unit. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt bitLength)
set_option autoImplicit false

def budget (D : ℕ) (r : Row) :=
  r.foldl (fun s kn => s + kn.2 * D^kn.1.length) 0

theorem product_le (D : ℕ) (x : List ℕ) (small : ∀ i, x.getD i 0 ≤ D)
    (k : Label) : prodAt x k ≤ D^k.length := by
  suffices h : ∀ a : ℕ, k.foldl (fun p i => p*x.getD i 0) a ≤ a * D^k.length by
    simpa only [one_mul,prodAt] using h 1
  induction k with
  | nil => simp
  | cons i k ih =>
    intro a
    rw [List.foldl_cons,List.length_cons,pow_succ',← mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (small i)))

theorem eval_le (D : ℕ) (x : List ℕ) (small : ∀ i, x.getD i 0 ≤ D) (r : Row) :
    evaluate x r ≤ budget D r := by
  suffices h : ∀ a : ℕ, a + evaluate x r ≤
      r.foldl (fun s kn => s + kn.2 * D^kn.1.length) a by
    simpa only [zero_add,budget] using h 0
  induction r with
  | nil => simp [evaluate]
  | cons p r ih =>
    intro a
    rw [evaluate,List.map_cons,List.sum_cons,← add_assoc,List.foldl_cons]
    refine le_trans ?_ (ih _)
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (product_le D x small p.1)) _) _

theorem row_le (D : ℕ) (rows : List Row) {r : Row} (mem : r ∈ rows) :
    budget D r ≤ bound D rows := by
  suffices h : ∀ a, a ≤ rows.foldl (fun t p => max t (budget D p)) a ∧
      ∀ p ∈ rows, budget D p ≤ rows.foldl (fun t p => max t (budget D p)) a from
    (h 0).2 r mem
  clear mem
  induction rows with
  | nil => simp
  | cons p rows ih =>
    intro a
    rw [List.foldl_cons]
    obtain ⟨le,all⟩ := ih (max a (budget D p))
    refine ⟨by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    exact all t ht

theorem fits (D : ℕ) (rows : List Row) (x : List ℕ) (small : ∀ i, x.getD i 0 ≤ D)
    {r : Row} (mem : r ∈ rows) (nd : Clean r) :
    value (labels rows) x r < 2^bitLength (bound D rows) := by
  rw [row_value x rows mem nd]
  exact lt_of_le_of_lt ((eval_le D x small r).trans (row_le D rows mem)) (Fees.bit_cap _)

#print axioms fits
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
