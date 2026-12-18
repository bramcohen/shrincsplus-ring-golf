import Uniform2754OrdinaryHistoryDrawMenus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run}
  {m : Paired.Mask} {x : Row H 8}

def firstPriced (q z : ℕ) (b : H → Run) (x : Row H 8) (d : Fin 4)
    (first : firstLoss (deficient b 8 x) [0,1,2,3] = some d)
    (limit : ℕ) (enough : (univ.filter fun i => b i ≠ .dark).card ≤ limit) (rule : Rules) (n : ℕ) : Menu q z b x where
  choices := (slot d (ceilingDepth d) rule n (univ.filter fun i => b i=.dark)
    (floorDue q z d limit)).choices
  low := (slot d (ceilingDepth d) rule n (univ.filter fun i => b i=.dark)
    (floorDue q z d limit)).low
  dark := by
    intro e he i t hit
    exact (mem_filter.mp (safeRun (ceilingDepth d) (catalogue d (ceilingDepth d)) (rule d) n _
      (univ.filter fun i => b i=.dark) (floorDue q z d limit) e he i t hit)).2
  cover := by
    intro o ho
    let B := univ.filter fun i => b i ≠ .dark
    obtain ⟨V,t,p,h⟩ := extract (A:=B) [0,1,2,3] ho.1 first
    have l : depth 32 d B.card ≤ ceilingDepth d := by
      unfold depth ceilingDepth
      split <;> omega
    have cost : floorDue q z d limit ≤ ∑ j ∈ V,(t j).credit (ceilingDepth d) := by
      have due : floorDue q z d limit ≤ invoice q z 32 d B.card :=
        Finset.inf'_le _ (mem_univ (⟨B.card,Nat.lt_succ_of_le enough⟩ : Fin (limit+1)))
      refine due.trans (p.1.trans (sum_le_sum (fun j _ => ?_)))
      exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.sub_le_sub_left l 9)) _
    have member := (fromPart B V t d p).2
    refine paidCatalogue _ _ (rule d) n ?_ cost member (fun i hi => (h i hi))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,ho.2 i _ (h i hi)⟩

#print axioms firstPriced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
