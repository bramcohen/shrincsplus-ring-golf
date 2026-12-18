import Uniform2754ChainBinsRadius
import Uniform2754ChainHistoryGroupDest
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L : Finset H}

def continues (x : Paired.Choice) := x.shape ≠ .dark ∧ output x = .center

def weighted (k : Kind) (q : Prop) (x : Paired.Choice) : ℚ :=
  if x.shape ≠ .dark ↔ q then base k x else 0

def part (u b : ℕ) (k : Kind) (q y : Prop) :=
  ∑ j : Fin (choices u b k).length, let x := (choices u b k).get j
    if continues x ↔ y then weighted k q x else 0

def census (Q : H → Prop → ℚ) (I : Finset H) (f : ℕ → ℚ) :=
  ∑ B ∈ I.powerset, (∏ j ∈ I, Q j (j ∈ B)) * f B.card

theorem censusEq (u b : ℕ) (s : H → Kind) (P : Finset H) (f : ℕ → ℚ) :
    (∑ k ∈ exactKeys u b s P, (∏ j, base (s j) (Group.route k j)) * f (follows (Group.route k))) =
      census (fun j => part u b (s j) (j ∈ P)) univ f := by
  unfold census part
  simp_rw [Fintype.prod_sum]
  simp only [sum_mul]
  rw [sum_comm]
  unfold exactKeys
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  let r := Group.route k
  let Y := univ.filter fun j => continues (r j)
  rw [sum_eq_single Y]
  · have eq (j) : continues (r j) ↔ j ∈ Y := by simp [Y]
    have eprod : (∏ j, @ite ℚ (continues ((choices u b (s j)).get (k j)) ↔ j ∈ Y)
          (@instDecidableIff _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (weighted (s j) (j ∈ P) ((choices u b (s j)).get (k j))) 0) =
        ∏ j, weighted (s j) (j ∈ P) (r j) := prod_congr rfl (fun j _ => if_pos (eq j))
    rw [eprod]
    have fy : follows (Group.route k) = Y.card := by
      apply congrArg Finset.card
      ext j
      rw [mem_filter,mem_filter];rfl
    rw [fy]
    split
    · rename_i h
      have e (j) : weighted (s j) (j ∈ P) (r j) = base (s j) (r j) := if_pos (h j)
      simp_rw [e]
      rfl
    rename_i h
    rw [not_forall] at h
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (show weighted (s j) (j ∈ P) (r j) = 0 from if_neg hj),zero_mul]
  · intro B _ n
    have h : ¬ ∀ j, continues (r j) ↔ j ∈ B := by
      intro h
      exact n (by ext j; simp [Y,h j])
    rw [not_forall] at h
    obtain ⟨j,hj⟩ := h
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ j) ?_) _
    exact if_neg hj
  simp

theorem high (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older) (l : L ⊆ Group.pool s .fresh)
    (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    scalarBill u b s A W L d T false =
      census (fun j => part u b (s j) (j ∈ roster s A W L)) univ
       (survivalCost d T (population s .center) (A.card+W.card+L.card)) := by
  unfold scalarBill
  simp only [Bool.false_eq_true,if_false,mul_one]
  rw [←sum_subset (rosterSub a w l) (fun k hk bad => by
    unfold base; rw [forcedZero k hk bad false false (fun _ => 0),zero_mul])]
  exact censusEq .. 
#print axioms high
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
