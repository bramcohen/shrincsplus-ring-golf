import Residual
namespace Short2755.Primary.EndPairs
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 4000000
variable {U : ℕ}

def last (p : Pth U) : Fin 8 := p.2 13
def changeLast (p : Pth U) (x : Fin 8) : Pth U :=
  (p.1,Function.update p.2 13 x)
def samePrefix (p q : Pth U) : Prop :=
  p.1 = q.1 ∧ ∀ i : Fin 14, i ≠ 13 → p.2 i = q.2 i

theorem value (p : Pth U) (x : Fin 8) : last (changeLast p x) = x := by
  change Function.update p.2 13 x 13 = x
  exact Function.update_self _ _ _
theorem inject (p : Pth U) : Function.Injective (changeLast p) := by
  intro x y e
  simpa only [value] using congrArg last e
theorem self (p : Pth U) : changeLast p (last p) = p := by
  exact Prod.ext rfl (Function.update_eq_self _ _)
theorem range (p q : Pth U) : samePrefix p q ↔ q = changeLast p (last q) := by
  constructor
  · rintro ⟨h,e⟩
    refine Prod.ext h.symm (funext ?_)
    intro i
    by_cases hi : i = 13
    · subst i
      exact (value p (last q)).symm
    · exact (e i hi).symm.trans (Function.update_of_ne hi _ _).symm
  · intro h
    rw [h]
    exact ⟨rfl,fun i hi => (Function.update_of_ne hi _ _).symm⟩

-- 0 is the diagonal, 1 the last bit, 2 the second bit, 3 the first.
def splitAtBit (a b : Fin 8) : ℕ :=
  if a = b then 0 else if a.val/2 = b.val/2 then 1 else
    if a.val/4 = b.val/4 then 2 else 3
def group (a : Fin 8) (k : ℕ) := univ.filter fun b => splitAtBit a b = k
theorem sizes (a : Fin 8) :
    (group a 1).card = 1 ∧ (group a 2).card = 2 ∧ (group a 3).card = 4 := by
  fin_cases a <;> decide +kernel

open scoped Classical in
theorem partition (p : Pth U) (f : Pth U → ℚ) :
    ∑ q : Pth U, f q = (∑ q ∈ univ.filter (fun q => ¬ samePrefix p q), f q) +
      f p + (∑ b ∈ group (last p) 1, f (changeLast p b)) +
      (∑ b ∈ group (last p) 2, f (changeLast p b)) +
      (∑ b ∈ group (last p) 3, f (changeLast p b)) := by
  have hset : univ.filter (samePrefix p) = univ.image (changeLast p) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_image]
    rw [range]
    constructor
    · exact fun h => ⟨last q,h.symm⟩
    · rintro ⟨b,rfl⟩
      rw [value]
  have hdiag : group (last p) 0 = {last p} := by
    have h : ∀ a : Fin 8, group a 0 = {a} := by decide +kernel
    exact h _
  have hpart : (∑ b : Fin 8, f (changeLast p b)) =
      ∑ k ∈ Finset.range 4, ∑ b ∈ group (last p) k, f (changeLast p b) := by
    simp only [group,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    have e : splitAtBit (last p) b < 4 := by unfold splitAtBit; split_ifs <;> decide
    simp [e]
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := samePrefix p) f,
      hset, sum_image (inject p).injOn, hpart]
  simp only [sum_range_succ, sum_range_zero, zero_add, hdiag, sum_singleton, self]
  ring
#print axioms partition
#print axioms sizes
end Short2755.Primary.EndPairs
