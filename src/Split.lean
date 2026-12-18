import Penultimate
import Plan
namespace Short2755.Primary.Deep
open ShrincsGolfCandidate.CodeW Finset EndPairs
set_option maxHeartbeats 4000000
variable {U : ℕ}
def before (p q : Pth U) (n : ℕ) : Prop :=
  p.1 = q.1 ∧ ∀ i : Fin 14, i.val < n → p.2 i = q.2 i

open scoped Classical in
noncomputable def weight (p : Pth U) (f : Pth U → ℚ) (n : ℕ) :=
  ∑ q ∈ univ.filter (fun q => before p q n), f q
open scoped Classical in
noncomputable def piece (p : Pth U) (f : Pth U → ℚ) (n : ℕ) :=
  ∑ q ∈ univ.filter (fun q => before p q n ∧ ¬before p q (n+1)), f q

theorem first (p q : Pth U) (i : Fin 14) :
    (before p q i.val ∧ ¬before p q (i.val+1)) ↔
    before p q i.val ∧ p.2 i ≠ q.2 i := by
  refine ⟨fun h => ⟨h.1,fun e => h.2 ⟨h.1.1,?_⟩⟩,
    fun h => ⟨h.1,fun b => h.2 (b.2 i (by omega))⟩⟩
  intro j hj
  by_cases eq : j = i
  · subst j; exact e
  exact h.1.2 j (by omega)

theorem step (p : Pth U) (f : Pth U → ℚ) (n : ℕ) :
    piece p f n = weight p f n - weight p f (n+1) := by
  classical
  unfold piece weight
  rw [eq_sub_iff_add_eq,add_comm]
  let s := univ.filter (fun q => before p q n)
  have h : s.filter (fun q => before p q (n+1)) = univ.filter (fun q => before p q (n+1)) := by
    ext q
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨⟨e.1,fun i hi => e.2 i (by omega)⟩,e⟩⟩
  rw [← h, ← filter_filter]
  exact sum_filter_add_sum_filter_not _ _ _

open scoped Classical in
theorem allSplits (p : Pth U) (f : Pth U → ℚ) (k : ℕ) (hk : k ≤ 13) :
    (∑ q ∈ univ.filter (fun q => ¬samePrefix p q), f q) =
      (∑ q ∈ univ.filter (fun q => ¬before p q k), f q) +
      ∑ n ∈ Ico k 13, piece p f n := by
  have h : samePrefix p = fun q => before p q 13 := by
    funext q
    apply propext
    exact ⟨fun e => ⟨e.1,fun i hi => e.2 i (by omega)⟩,
      fun e => ⟨e.1,fun i hi => e.2 i (by omega)⟩⟩
  have a (n : ℕ) : weight p f n + (∑ q ∈ univ.filter (fun q => ¬before p q n), f q)
      = ∑ q, f q := sum_filter_add_sum_filter_not _ _ _
  rw [h]
  simp_rw [step]
  have t := sum_Ico_eq_sub hk (f:=fun n => weight p f n - weight p f (n+1))
  rw [t,sum_range_sub',sum_range_sub']
  linarith only [a 13,a k]
#print axioms first
#print axioms allSplits
end Short2755.Primary.Deep
