import TrioEarlyBook
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
attribute [local irreducible] shadows
variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q)
    (b : Bool) (x t : Batch q)
def eachCharge (j k : Fin q) : ℚ := (fiber D p c b x t j k).card
def Y (s : ℕ) : ℚ := 2*(fixedEnds D p s).card
def L (s : ℕ) : ℚ := (fixedStarts D p s).card
def W (s : ℕ) : ℚ := (poolStarts D p c x s).card
def rhs (j) := reserve D c b +
    pooled (free D c) (rightPool (free D c) (seeds D p c x) (y D p c b x j)) t
theorem eachTwo (hp : ∀ j, p j<4194304) (j k) :
    eachCharge D p c b x t j k ≤ 2 := by
  have h := rowBase (fiber D p c b x t j k) (wires D p c x t) k (y D p c b x j)
    (fun n hn => ⟨atY D p c b x t hp j k n hn,(mem_filter.mp hn).2.2.1⟩)
  unfold eachCharge
  exact_mod_cast h
theorem markedSum (hp : ∀ j, p j<4194304) (j) :
    (∑ k ∈ D, eachCharge D p c b x t j k) ≤
      if j∈D then 0 else Y D p (z p c b) := by
  have support (k) (hk : k ∈ D) (n) (h : n ∈ fiber D p c b x t j k) :
      j∉D ∧ k ∈ fixedEnds D p (z p c b) := by
    obtain ⟨r,_,he,ne⟩ := mem_filter.mp h
    have hz := (mem_filter.mp r).2.1
    rw [fixed _ _ _ _ _ _ (Or.inr rfl)] at hz
    rw [fixed _ _ _ _ _ _ (Or.inl hk)] at he
    exact ⟨fun e => ne ⟨e,hk⟩,mem_filter.mpr ⟨hk,endHit _ _ _ he hz⟩⟩
  have cap (k) (hk : k ∈ D) : eachCharge D p c b x t j k ≤
      if j∈D then 0 else if k∈fixedEnds D p (z p c b) then 2 else 0 := by
    by_cases h : (fiber D p c b x t j k).Nonempty
    · obtain ⟨n,hn⟩ := h
      have hl := support k hk n hn
      rw [if_neg hl.1,if_pos hl.2]
      exact eachTwo _ _ _ _ _ _ hp _ _
    simp only [eachCharge,not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    split_ifs <;> norm_num
  apply (sum_le_sum cap).trans
  by_cases h : j∈D
  · simp [h]
  simp only [if_neg h,←sum_filter,sum_const,nsmul_eq_mul]
  have e : (D.filter fun k => k ∈ fixedEnds D p (z p c b))=fixedEnds D p (z p c b) := by
    ext
    simp [fixedEnds]
  rw [e,Y,mul_comm]

theorem unmarkedSelf (hp : ∀ j, p j<4194304) (j) (hc : c∉D) :
    eachCharge D p c b x t j c ≤ reserve D c b := by
  unfold reserve
  rw [if_neg hc]
  split
  · exact eachTwo _ _ _ _ _ _ hp _ _
  rename_i neg
  have emp : fiber D p c b x t j c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    have m := (mem_filter.mp hn).2.2.1
    have w := (mem_filter.mp (mem_filter.mp hn).1).2.1
    rw [show b=false by cases b <;> simp_all] at w
    exact selfZero _ _ w m
  simp [eachCharge,emp]
theorem fullRow (hp : ∀ j, p j<4194304) (j) :
    (∑ k, eachCharge D p c b x t j k) ≤
      rhs D p c b x t j + if j∈D then 0 else Y D p (z p c b) := by
  rw [←sum_add_sum_compl (free D c),free,compl_compl]
  have random : (∑ k ∈ free D c, eachCharge D p c b x t j k) ≤
      pooled (free D c) (rightPool (free D c) (seeds D p c x) (y D p c b x j)) t := by
    apply sum_le_sum
    intro k hk
    apply rowRight _ _ _ k hk _ (fiber D p c b x t j k)
    intro n hn
    obtain ⟨h,_,v,_⟩ := mem_filter.mp hn
    exact ⟨atY _ _ _ _ _ _ hp _ _ _ hn,v,(mem_filter.mp (mem_filter.mp h).1).2.2.2.2.2⟩
  have left := markedSum D p c b x t hp j
  by_cases h : c∈D
  · rw [insert_eq_of_mem h,rhs,reserve,if_pos h,zero_add]
    simpa only [free,insert_eq_of_mem h] using add_le_add random left
  rw [sum_insert h,rhs,add_comm (reserve _ _ _),add_assoc]
  exact add_le_add random (add_le_add (unmarkedSelf D p c b x t hp j h) left)
theorem billRows (hp : ∀ j, p j<4194304) :
    ((mids D p c b x t).card:ℚ) ≤
      (∑ j ∈ starts D p c x (z p c b), rhs D p c b x t j) +
      W D p c x (z p c b)*Y D p (z p c b) := by
  apply (coverRows D p c b x t hp).trans
  apply (sum_le_sum fun j _ => fullRow D p c b x t hp j).trans
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have e : ((starts D p c x (z p c b)).filter fun j => j∉D) = poolStarts D p c x (z p c b) := by
    ext j
    rw [mem_filter]
    exact ⟨fun h => (which D p c x _ j h.1).mp h.2,fun h =>
      ⟨mem_union_right _ h,(which D p c x _ j (mem_union_right _ h)).mpr h⟩⟩
  rw [sum_ite,e,sum_const_zero,zero_add,sum_const,nsmul_eq_mul,W]
#print axioms billRows
end Early
end Window
end
end Short2755.Primary.TrioCross
