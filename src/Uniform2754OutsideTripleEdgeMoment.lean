import Uniform2754HighSourceTail
import Uniform2754HighSourceLength
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
variable {α : Type} [DecidableEq α]

theorem orderedStep (s : Finset α) (r : α → ℚ) (j : ℕ) :
    orderedCost s r (j+1) = ∑ x ∈ s, r x * orderedCost (s.erase x) r j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have z : powersetCard (j+1) (∅ : Finset α) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have b := card_le_card (mem_powersetCard.mp ht).1
      rw [(mem_powersetCard.mp ht).2,card_empty] at b
      omega
    simp [orderedCost,subsetCost,z]
  | @insert a s h ih =>
    rw [markerUpdate _ _ h,sum_insert h,erase_insert h]
    cases j with
    | zero =>
      rw [ih 0]
      simp [orderedCost,subsetCost,add_comm]
    | succ j =>
      have eq : (∑ x ∈ s,r x * orderedCost ((insert a s).erase x) r (j+1)) =
          orderedCost s r (j+2) + (j+1:ℚ)*r a*orderedCost s r (j+1) := by
        rw [ih (j+1),ih j,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        have neq : x ≠ a := by rintro rfl; exact h hx
        rw [erase_insert_of_ne neq.symm, markerUpdate _ _ (fun ha => h (mem_erase.mp ha).2)]
        ring
      rw [eq,Nat.cast_succ]
      ring

/-- After j requests, only the mass of the remaining labels matters. -/
theorem orderedTail (s : Finset α) (r : α → ℚ) (j d : ℕ) (C : ℚ)
    (nn : ∀ x,0 ≤ r x) (pos : 0 ≤ C)
    (cap : ∀ t ⊆ s, t.card ≤ s.card-j → ∑ x ∈ t,r x ≤ C) :
    orderedCost s r (j+d) ≤ orderedCost s r j * C^d := by
  induction j generalizing s with
  | zero =>
    have goal : orderedCost s r 0 = 1 := by simp [orderedCost,subsetCost]
    rw [goal,one_mul,zero_add]
    apply le_trans _ (pow_le_pow_left₀ (sum_nonneg fun _ _ => nn _)
      (cap s (Subset.refl _) (by omega)) d)
    unfold orderedCost
    have h := subsetFactorial s r nn d
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℚ)<d.factorial)).mp h
  | succ j ih =>
    rw [Nat.succ_add,orderedStep,orderedStep _ _ j,sum_mul]
    apply sum_le_sum
    intro x hx
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (ih (s.erase x) ?_) (nn x)
    intro t ht lim
    refine cap t (Subset.trans ht (erase_subset _ _)) ?_
    rw [card_erase_of_mem hx] at lim
    omega

/-- Release premiums can be tracked by an excess over two, even when the
identity of every high-premium label depends on the current prefix. -/
theorem seventh (s : Finset α) (r : α → ℚ) (d : ℕ)
    (nn : ∀ x,0 ≤ r x) (extra : ∑ x ∈ s,max 0 (2048*r x - 2) ≤ 24) :
    orderedCost s r (7+d) ≤ orderedCost s r 7 * ((2*((s.card-7:ℕ):ℚ)+24)/2048)^d := by
  refine orderedTail s r 7 d _ nn (by positivity) ?_
  intro t ht lim
  have h : (∑ x ∈ t, (2048*r x-2)) ≤ 24 := by
    exact le_trans (sum_le_sum fun _ _ => le_max_right _ _)
      ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => le_max_left ..)).trans extra)
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  have b : (t.card:ℚ) ≤ ((s.card-7 : ℕ):ℚ) := by exact_mod_cast lim
  linarith

open scoped Classical
open Contacts

variable {n t h : ℕ} {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}

theorem distinctSeven (e : Cover.Complete f p t h xs) (hh : h≤11) (len : 7≤xs.length) :
    7 ≤ (owners xs).card := by
  by_cases bound : xs.length ≤ 11
  · have no : repeatedSet xs = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have u := (returnInfo e hh a (mem_filter.mp ha).2).2.2.1
      omega
    have u := census e hh
    rw [no,card_empty] at u
    omega
  have u := twoExtra e hh
  omega

theorem shapeExtension (e : Cover.Complete f p t h xs) (hh : h≤11) (len : 7≤xs.length)
    (r : Fin n → ℚ) (nn : ∀ x,0 ≤ r x) (extra : ∑ x,max 0 (2048*r x - 2) ≤ 24) :
    orderedCost univ r (owners xs).card ≤
      orderedCost univ r 7 * ((2*((n-7:ℕ):ℚ)+24)/2048)^((owners xs).card-7) := by
  have u := seventh univ r ((owners xs).card-7) nn extra
  rw [card_univ,Fintype.card_fin,Nat.add_sub_of_le (distinctSeven e hh len)] at u
  exact u

#print axioms shapeExtension
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
