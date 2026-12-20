import Uniform2754HighSourceOrderedEventOrdTransferPlan

/-! Match a parent plan to the corresponding split at each child.
The pattern set need only contain the plans with nonzero charge. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def probe (a b : Totals) : ℕ := if b = a then 1 else 0

def incomingPlan (σ : Equiv.Perm ι) (y : Plan ι) : Plan ι :=
  fun i => ((y i).1,(y (σ.symm i)).2)

def asPattern (x : Plan ι) : Pattern ι :=
  (fun i => decide (0 < (x i).1),fun i => decide (0 < (x i).2))

theorem incoming_dist (x : Plan ι) (n : ι → ℕ) (h : ∀ i, (x i).1 + (x i).2 = n i) :
    x ∈ distribution n (asPattern x) :=
  Fintype.mem_piFinset.mpr fun i => (split_iff _ _ _ _ _).mpr ⟨h i,rfl,rfl⟩

def MatchesSlots (s : List (ι × Bool)) (d : ι → Supply) (m : ι → ℕ) : Prop :=
  ∀ i a, localsAt i s (probe a) = ways (d i) (m i) a.1 a.2

theorem collect_plans (σ : Equiv.Perm ι) (s : List (ι × Bool)) (d : ι → Supply)
    (m n : ι → ℕ) (Z : Finset (Pattern ι)) (f : Plan ι → ℕ)
    (hs : MatchesSlots s d m)
    (hf : ∀ y, f y ≤ 1)
    (hc : ∀ y, f y ≠ 0 → asPattern (incomingPlan σ y) ∈ Z ∧
      ∀ i, ((incomingPlan σ y) i).1 + ((incomingPlan σ y) i).2 = n i) :
    integrate s f ≤ ∑ z ∈ Z, countAt σ d n m z := by
  let g := fun (x : Plan ι) (i : ι) => probe ((x i).1,(x (σ i)).2)
  let test := fun (x y : Plan ι) => ∏ i, g x i (y i)
  have h (y : Plan ι) : f y ≤ ∑ z ∈ Z, ∑ x ∈ distribution n z, test x y := by
    by_cases hy : f y = 0
    · simp [hy]
    obtain ⟨hz,hn⟩ := hc y hy
    refine le_trans ?_ (single_le_sum (f := fun z => ∑ x ∈ distribution n z, test x y)
      (fun _ _ => Nat.zero_le _) hz)
    refine le_trans ?_ (single_le_sum (f := fun x => test x y) (fun _ _ => Nat.zero_le _)
      (incoming_dist _ _ hn))
    simpa [test,g,probe,incomingPlan] using hf y
  refine (integrate_mono s h).trans_eq ?_
  rw [integrate_sum s Z (fun z y => ∑ x ∈ distribution n z, test x y)]
  refine sum_congr rfl fun z _ => ?_
  rw [integrate_sum s _ test]
  refine sum_congr rfl fun x _ => ?_
  exact (integrate_product s (g x)).trans (prod_congr rfl fun i _ => hs i _)

#print axioms collect_plans
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
