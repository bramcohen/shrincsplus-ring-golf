import Uniform2754HighSourceOrderedEventOrdPinBranch
import Uniform2754HighSourceOrderedEventOrdForestPays

/-! Combine the root emissions into a single product over dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable (R : ℕ → Finset Site) (P : Finset Pin) (E : Field) (L : ForestJoint.Label)

theorem release_single (t : ℕ) (x : Site) (h : R t = {x}) (A : Finset Pin) :
    ForestJoint.release R P E L t A = (branch R P E L t x).coeff A := by
  rw [branch_coeff]
  unfold ForestJoint.release ForestJoint.cost
  rw [h]
  simp only [prod_singleton]
  rfl

private theorem empty_sum {ι : Type} [DecidableEq ι] [Fintype ι]
    {p : (ι → Finset Pin) → Prop} (hp : p fun _ => ∅) (f : (ι → Finset Pin) → ℝ) :
    ∑ g ∈ (Fintype.piFinset fun _ : ι => (∅ : Finset Pin).powerset).filter p, f g =
      f fun _ => ∅ := by
  rw [sum_eq_single (fun _ => ∅)]
  · intro g hg hne
    exact (hne (mem_piFinset_empty_powerset rfl (mem_filter.mp hg).1)).elim
  · intro hn
    exact (hn (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => empty_mem_powerset _),
      hp⟩)).elim

theorem release_empty (t : ℕ) (h : R t = ∅) (A : Finset Pin) :
    ForestJoint.release R P E L t A = (1 : PinFlow Pin).coeff A := by
  have hk : kids (∅ : Finset Site) = ∅ := by ext c; simp [mem_kids]
  rw [ForestJoint.release,h,one_coeff]
  split
  next ha =>
    subst A
    rw [empty_sum (splitsR_const_empty _),prod_empty]
  next ha =>
    refine sum_eq_zero fun g hg => ?_
    have hu := (mem_filter.mp hg).2.2.2
    simp only [hk,biUnion_empty] at hu
    exact (ha hu.symm).elim

def forestProduct (n t : ℕ) :=
  ∏ i ∈ range n, ∏ x ∈ R (t+i), branch R P E L (t+i) x

theorem forest_coeff (h : ∀ s, R s = ∅ ∨ ∃ x, R s = {x}) (n t : ℕ) (A : Finset Pin) :
    (forestProduct R P E L n t).coeff A = budget R P E L n t A := by
  induction n generalizing t A with
  | zero => simp [forestProduct,one_coeff,budget]
  | succ n ih =>
    have hs : forestProduct R P E L (n+1) t =
        (∏ x ∈ R t, branch R P E L t x) * forestProduct R P E L n (t+1) := by
      simp [forestProduct,prod_range_succ',Nat.add_comm 1,Nat.add_assoc,mul_comm]
    rw [hs,mul_coeff,budget]
    refine sum_congr rfl fun B _ => ?_
    rw [ih]
    rcases h t with ht|⟨x,ht⟩
    · rw [release_empty R P E L t ht B,ht,prod_empty]
    · rw [release_single R P E L t x ht B,ht,prod_singleton]

theorem joint_coeff (b : ℕ → ℚ) (h : ∀ s, R s = ∅ ∨ ∃ x, R s = {x}) (N : ℕ) :
    ForestJoint.joint R b P E N =
      (forestProduct R P E (labels R b P E N) N 0).coeff P :=
  (forest_coeff R P E _ h N 0 P).symm

#print axioms joint_coeff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
