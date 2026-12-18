import Uniform2754OrdinaryHistoryDraws
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {S U : Finset H} {o : Plan H}
  {C : Finset Wide.Ticket} {J h k : ℕ}


def coveredScores (J : ℕ) (C : Finset Wide.Ticket) (o : Plan H) (f : H → ℕ) (S : Finset H) :=
  ∀ i ∈ S,0 < f i → ∃ t ∈ C,t.credit J = f i ∧ o i=some t

theorem runValue (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (f : H → ℕ)
    (o : Plan H) (n h : ℕ) (S : Finset H) (k : ℕ)
    (ok : coveredScores J C o f S) (bound : ∀ i ∈ S,f i ≤ h) (pay : k ≤ ∑ i ∈ S,f i) :
    1 ≤ value (run J C rule n h S k) o := by
  induction n generalizing h S k with
  | zero => exact (unitValue o).symm.le
  | succ n ih =>
    rw [run]
    by_cases z : k=0
    · rw [if_pos z,unitValue]
    rw [if_neg z]
    cases rule h k with
    | stop => exact (unitValue o).symm.le
    | draw =>
      rw [stackValue]
      let F := fun V r => value (run J C rule n h V r) o
      have paid : 1 ≤ actualDraw S f k F :=
        actualPaid pay (Nat.pos_of_ne_zero z) fun V sub r p =>
          ih h V r (fun i hi => ok i (sub hi)) (fun i hi => bound i (sub hi)) p
      refine paid.trans (sum_le_sum fun i hi => ?_)
      rw [one_mul,stackValue]
      by_cases b : 0 < f i
      · obtain ⟨t,ht,eq,hit⟩ := ok i hi b
        have mem : f i ∈ live J C h :=
          mem_filter.mpr ⟨mem_image.mpr ⟨t,ht,eq⟩,b,bound i hi⟩
        refine le_trans ?_ (single_le_sum (fun v _ =>
          mul_nonneg (by positivity) (nonneg _ _)) mem)
        rw [joinValue]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_mul_of_one_le_left (nonneg _ _) (pickValue ?_)
        intro j hj
        rw [mem_singleton.mp hj]
        exact ⟨t,mem_filter.mpr ⟨ht,eq⟩,hit⟩
      rw [show f i=0 by omega,Nat.zero_min,Nat.cast_zero,zero_div,zero_mul]
      exact sum_nonneg fun v _ => mul_nonneg (by positivity) (nonneg _ _)
    | split c =>
      dsimp only
      by_cases cap : k ≤ c*h
      · rw [if_pos cap,stackValue]
        let F := fun V r => value (run J C rule n (belowHeight J C h) V r) o
        have paid : 1 ≤ topMass S f h k c F := by
          refine splitPaid pay cap bound (fun _ _ => nonneg _ _) ?_
          intro V sub r p lt
          apply ih _ _ _ (fun i hi => ok i (sub hi)) _ p
          intro i hi
          by_cases b : 0 < f i
          · obtain ⟨t,ht,eq,_⟩ := ok i (sub hi) b
            exact le_sup (f:=id) (b:=f i)
              (mem_filter.mpr ⟨mem_image.mpr ⟨t,ht,eq⟩,lt i hi⟩)
          omega
        let L := ((S.filter fun i => f i=h).powerset.filter fun U => U.card ≤ c)
        have sub : L ⊆ S.powerset.filter (fun U => U.card ≤ c) := by
          intro U hu
          obtain ⟨v,t⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp v).trans (filter_subset ..)),t⟩
        refine paid.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
          (fun _ _ _ => mul_nonneg zero_le_one (nonneg _ _))))
        apply sum_le_sum
        intro U hu
        rw [one_mul,joinValue]
        have a : 1 ≤ value (pick U (supportedAt J C h)) o := by
          apply pickValue
          intro i hi
          obtain ⟨mem,eq⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hu).1 hi)
          have hp : 0 < h := Nat.pos_of_ne_zero (by rintro rfl;simp [z] at cap)
          obtain ⟨t,ht,e,hit⟩ := ok i mem (eq.symm ▸ hp)
          exact ⟨t,mem_filter.mpr ⟨ht,e.trans eq⟩,hit⟩
        split
        · rw [unitValue,mul_one];exact a
        exact le_mul_of_one_le_left (nonneg _ _) a
      rw [if_neg cap,unitValue]

theorem paidCatalogue (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (n : ℕ)
    {t : H → Wide.Ticket} (sub : U ⊆ S) (pay : k ≤ ∑ i ∈ U,(t i).credit J)
    (valid : ∀ i ∈ U,t i ∈ C) (hit : ∀ i ∈ U,o i=some (t i)) :
    1 ≤ value (run J C rule n (ceiling J C) S k) o := by
  let f := fun i => if i ∈ U then (t i).credit J else 0
  refine runValue J C rule f o n _ _ _ ?_ ?_ ?_
  · intro i _ b
    have hi : i ∈ U := by by_contra ne;simp [f,ne] at b
    exact ⟨t i,valid i hi,(if_pos hi).symm,hit i hi⟩
  · intro i _
    unfold f
    split
    · rename_i hi
      exact le_sup (f:=id) (b:=(t i).credit J) (mem_image.mpr ⟨t i,valid i hi,rfl⟩)
    exact Nat.zero_le _
  unfold f
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  exact pay

#print axioms paidCatalogue
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
