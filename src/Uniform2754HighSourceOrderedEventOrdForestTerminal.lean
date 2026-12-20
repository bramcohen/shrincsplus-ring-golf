import Uniform2754HighSourceOrderedEventOrdForestNormal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

open Finset ForestMass RunChain
open scoped Classical

variable {roots : ℕ → Finset Site} {b : ℕ → ℚ} {E : Field} {P : Finset Pin}
  {p : Pin} {t N : ℕ} {A : Finset Pin}

private theorem children_zero {L : Label} {x c : Site} {g : Site → Finset Pin}
    (hc : c ∈ kids {x}) (hp : p ∈ g c) (hz : L (t+1) c (g c) = 0) :
    children roots P E L t x g = 0 := by
  apply prod_eq_zero hc
  have hn : g c ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hp⟩
  simp [leg,hn,hz]

theorem label_terminal (hp : p ∈ A) (hn : t+N ≤ p.1) (x : Site) :
    label roots b P E N t x A = 0 := by
  induction N generalizing t x A with
  | zero => rfl
  | succ n ih =>
    simp only [label]
    split
    · rfl
    refine mul_eq_zero_of_right _ ?_
    unfold cost
    apply sum_eq_zero
    intro g hg
    have hsplit := (mem_filter.mp hg).2
    have pne : p ≠ (t,x) := by intro h; rw [h] at hn; simp only at hn; omega
    have hm := mem_erase.mpr ⟨pne,hp⟩
    rw [← hsplit.2.2] at hm
    obtain ⟨c,hc,hpc⟩ := mem_biUnion.mp hm
    exact children_zero hc hpc (ih hpc (by omega) c)

theorem release_terminal (hp : p ∈ A) (hn : N ≤ p.1) :
    release roots P E (labels roots b P E N) t A = 0 := by
  unfold release
  apply sum_eq_zero
  intro g hg
  have hsplit := (mem_filter.mp hg).2
  rw [← hsplit.2.2] at hp
  obtain ⟨c,hc,hpc⟩ := mem_biUnion.mp hp
  obtain ⟨x,hx,j,hj⟩ := (mem_kids _ _).mp hc
  apply prod_eq_zero hx
  apply children_zero ((mem_kids _ _).mpr ⟨x,mem_singleton_self _,j,hj⟩) hpc
  unfold labels
  by_cases ht : t+1 ≤ N
  · exact label_terminal hpc (by omega) c
  · rw [Nat.sub_eq_zero_of_le (by omega),label]

theorem budget_terminal (hp : p ∈ A) (hn : N ≤ p.1) (n : ℕ) :
    budget roots P E (labels roots b P E N) n t A = 0 := by
  induction n generalizing t A with
  | zero => simp [budget,nonempty_iff_ne_empty.mp (show A.Nonempty from ⟨p,hp⟩)]
  | succ n ih =>
    rw [budget]
    apply sum_eq_zero
    intro B _
    by_cases h : p ∈ B
    · rw [release_terminal h hn,zero_mul]
    · rw [ih (mem_sdiff.mpr ⟨hp,h⟩),mul_zero]

theorem joint_terminal (hp : p ∈ P) (hn : N ≤ p.1) :
    joint roots b P E N = 0 := budget_terminal hp hn _

#print axioms joint_terminal
end

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass
open scoped Classical
noncomputable section

variable {N : ℕ} {R : ℕ → Slice} (h : Bool) (path : ℕ → Site)

theorem charge_terminal {Y : Family N} (hy : ¬ TailEmpty N Y) :
    jointCharge h path Y = 0 := by
  unfold TailEmpty at hy
  push Not at hy
  obtain ⟨i,hi,hy⟩ := hy
  obtain ⟨x,hx⟩ := hy
  have hp : (0+i.val,x) ∈ pinsOf 0 Y := mem_pinsOf.mpr ⟨i,x,hx,rfl⟩
  exact ForestJoint.joint_terminal hp (by simpa using hi)

def lastAt (R : ℕ → Slice) (N t : ℕ) :=
  (RunChain.tail R N t).filter (TailEmpty (t+1))

theorem tail_step (t : ℕ) :
    ∑ Y ∈ RunChain.tail R N t, jointCharge h path Y =
      (∑ Y ∈ lastAt R N t, jointCharge h path Y) +
      ∑ Y ∈ RunChain.tail R N (t+1), jointCharge h path Y := by
  have eq : (RunChain.tail R N t).filter (fun Y => ¬ TailEmpty (t+1) Y) =
      RunChain.tail R N (t+1) := by
    ext Y
    simp only [RunChain.tail,mem_filter]
    exact ⟨fun u => ⟨u.1.1,u.2⟩, fun u =>
      ⟨⟨u.1,fun v => u.2 (fun i hi => v i (by omega))⟩,u.2⟩⟩
  exact (sum_filter_add_sum_filter_not (RunChain.tail R N t) (TailEmpty (t+1))
    (jointCharge h path)).symm.trans (by rw [eq]; rfl)

theorem tail_dates (hn : N ≤ 46) :
    ∑ Y ∈ RunChain.tail R N 42, jointCharge h path Y =
      ∑ t ∈ Ico 42 46, ∑ Y ∈ lastAt R N t, jointCharge h path Y := by
  have zero : ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun he => (mem_filter.mp hy).2 (fun i hi => he i (by omega))
  have aux (t : ℕ) (ht : t ≤ 46) :
      ∑ Y ∈ RunChain.tail R N t, jointCharge h path Y =
        ∑ j ∈ Ico t 46, ∑ Y ∈ lastAt R N j, jointCharge h path Y := by
    induction ht using Nat.decreasingInduction with
    | self => simpa using zero
    | of_succ t ht ih =>
      have eq : Ico t 46 = insert t (Ico (t+1) 46) := by
        ext k; simp only [mem_Ico,mem_insert]; omega
      rw [tail_step h path t,ih,eq,sum_insert (by simp)]
  exact aux 42 (by decide)

#print axioms tail_dates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
