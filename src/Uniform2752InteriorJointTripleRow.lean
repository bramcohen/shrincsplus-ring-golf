import Uniform2752InteriorBandTriples
import Uniform2752InteriorBandLevelValue
import Uniform2752InteriorBandSieveUpperRef

/-! JointTripleRow2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset RootElim Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def classLists (a : ℕ) (j : Fin 6) :=
  triples.filter fun xs => (∀ x ∈ xs, a ≤ x.1.val) ∧
    ∃ x ∈ xs, x.1 = j ∧ x.2.val = 2^j.val

def copies (a : ℕ) (j : Fin 6) : ℕ :=
  if j.val = 0 then (if a = 0 then 1 else 0) else if j.val = 1 then 2-a else 0

theorem classSize : ∀ a : Fin 3, ∀ j : Fin 6,
    (classLists a.val j).card = copies a.val j := by
  intro a j
  fin_cases a <;> fin_cases j <;>
    simp only [classLists, triples, copies, Finset.filter_insert, Finset.filter_singleton,
      List.forall_mem_cons, List.exists_mem_cons, List.not_mem_nil, false_or, and_true,
      List.forall_mem_nil, exists_false, or_false] <;> decide

theorem upperTriple (q r a : ℕ) (K : ℕ → ℕ) :
    upperRef q r a true K = [0, if a = 0 then ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) else 0,
      ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) * (2-a)] := by
  unfold upperRef
  rw [if_pos rfl]

theorem tripleEntry (q r a : ℕ) (K : ℕ → ℕ) (j : Fin 6) :
    (upperRef q r a true K).getD (j.val+1) 0 =
      ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) * copies (min a 2) j := by
  rw [upperTriple]
  generalize ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) = x
  have sub : 2 - min a 2 = 2 - a := by omega
  have eq : min a 2 = 0 ↔ a = 0 := by omega
  obtain ⟨j, hj⟩ := j
  match j, hj with
  | 0, _ =>
    show (if a = 0 then x else 0) = x * (if (0 : ℕ) = 0 then (if min a 2 = 0 then 1 else 0)
      else if (0 : ℕ) = 1 then 2 - min a 2 else 0)
    rw [if_pos rfl]
    by_cases ha : a = 0
    · rw [if_pos ha, if_pos (eq.mpr ha), mul_one]
    · rw [if_neg ha, if_neg (fun h => ha (eq.mp h)), mul_zero]
  | 1, _ =>
    show x * (2 - a) = x * (if (1 : ℕ) = 0 then (if min a 2 = 0 then 1 else 0)
      else if (1 : ℕ) = 1 then 2 - min a 2 else 0)
    rw [if_neg (by decide), if_pos rfl, sub]
  | n+2, _ =>
    show (0 : ℕ) = x * (if n+2 = 0 then (if min a 2 = 0 then 1 else 0)
      else if n+2 = 1 then 2 - min a 2 else 0)
    rw [if_neg (by omega), if_neg (by omega), mul_zero]

theorem tripleUnit (r : ℕ) :
    Model.falling (r : ℚ) 2048 3 ≤
      (ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) : ℚ) / SCALE := by
  apply (Small.fall_le (R := r) le_rfl 3).trans
  have f : Small.fallNat r 3 = r * (r-1) * (r-2) := by
    simp [Small.fallNat,prod_range_succ]
  rw [f,div_le_div_iff₀ (by positivity) (by unfold SCALE; positivity)]
  have h (n : ℕ) : n ≤ ceildiv n (B^3) * 2048^3 := by
    unfold ceildiv B
    omega
  exact_mod_cast h (r * (r-1) * (r-2) * SCALE)

theorem tripleRow {ι : Type} (M : Finset (Finset ι)) (q r a : ℕ) (K : ℕ → ℕ)
    (j : Fin 6) (xs : Finset ι → List Arc) (inj : Set.InjOn xs M)
    (shape : ∀ m ∈ M, m.card = 3 ∧ xs m ∈ classLists a j) :
    ∑ m ∈ M, Model.falling (r : ℚ) 2048 m.card ≤
      ((upperRef q r a true K).getD (j.val+1) 0 : ℚ) / SCALE := by
  have bound : M.card ≤ copies (min a 2) j := by
    refine le_trans ?_ (classSize ⟨min a 2,by omega⟩ j).le
    refine card_le_card_of_injOn xs ?_ inj
    intro m hm
    obtain ⟨h,l,u⟩ := mem_filter.mp (shape m hm).2
    exact mem_filter.mpr ⟨h,fun x hx => le_trans (min_le_left _ _) (l x hx),u⟩
  rw [tripleEntry,Nat.cast_mul,mul_comm _ (copies (min a 2) j : ℚ),mul_div_assoc]
  let v := (ceildiv (r * (r-1) * (r-2) * SCALE) (B^3) : ℚ) / SCALE
  refine le_trans (b := ∑ _m ∈ M, v) (sum_le_sum (fun m hm => ?_)) ?_
  · rw [(shape m hm).1]
    exact tripleUnit r
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by unfold v; positivity)

#print axioms classSize
#print axioms upperTriple
#print axioms tripleEntry
#print axioms tripleUnit
#print axioms tripleRow
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
