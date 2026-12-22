import Uniform2754LateWeightedMoment
import Uniform2754LateWeightedQuick

/-! A zero mask contributes exactly the alphabet size. The remaining masks
are sorted before looking up a moment. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

theorem product_normal (b z : ℕ) (ms : List ℕ) :
    (ms.map (below b z)).prod = wordCount b ^ (ms.length - (canonical ms).length) *
      ((canonical ms).map (below b z)).prod := by
  unfold canonical
  have perm := List.perm_insertionSort (· ≤ ·) (ms.filter (· != 0))
  rw [perm.length_eq,(perm.map (below b z)).prod_eq]
  clear perm
  induction ms with
  | nil => simp
  | cons x xs ih =>
    have le := List.length_filter_le (fun m : ℕ => m != 0) xs
    by_cases h : x = 0
    · subst x
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,if_false,
        List.length_cons,List.map_cons,List.prod_cons,ih]
      rw [show xs.length+1-(xs.filter (· != 0)).length =
        xs.length-(xs.filter (· != 0)).length+1 by omega,pow_succ',mul_assoc]
      rfl
    · have e : (x != 0) = true := by simpa using h
      simp only [List.filter_cons,e,if_true,List.length_cons,List.map_cons,List.prod_cons,
        Nat.add_sub_add_right,ih]
      exact mul_left_comm _ _ _

theorem exact_normal (b : ℕ) (ms : List ℕ) :
    exactMoment b ms = wordCount b ^ (ms.length - (canonical ms).length) *
      exactMoment b (canonical ms) := by
  unfold exactMoment
  induction choices b with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add,product_normal b z ms]

theorem lookup_eq {b : ℕ} {l : List Target} {c : Tree}
    (tab : checkTable b l) (ok : c.check (testMoment l)) (ms : List ℕ) :
    lookupMoment b c ms = exactMoment b ms := by
  unfold lookupMoment
  dsimp only
  split
  next v hit =>
    have test := Tree.sound ok _ _ _ hit
    obtain ⟨bound,e⟩ := (Bool.and_eq_true _ _).mp test
    rw [←eq_of_beq e,moment_eq tab _ (by simpa [List.all_eq_true] using bound)]
    exact (exact_normal _ _).symm
  · rfl

#print axioms lookup_eq
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
