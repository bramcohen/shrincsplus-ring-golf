import Uniform2754OrderedRegroup
import Uniform2754OrderedEffective
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset Paired Paired.Forest.Single.Prefix.Mixed
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (atTime)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000



variable (k : Fin 3) (p : Fin 44) (m t : ℕ)

def adjusted (a : Group) : Rates :=
  let R := ceilingRates k p.val 36 m (grouped 8 false) a
  if a.1 = 1 ∧ m < 5+(36-(p.val+1))-t then { R with selected := 0 } else R

theorem adjusted_nn (a : Group) : Nonnegative (adjusted k p m t a) := by
  have h := ratePos k p.val 36 m (grouped 8 false) a
  unfold adjusted
  dsimp only
  split
  · exact ⟨le_rfl,h.live,h.away,h.fresh⟩
  exact h

theorem compare_one (s : Status) (h : ageAt 8 s = 1 → fullRadius s ≤ budget t) :
    Beats (ceilingRates k p.val 36 m familyCode (familyCode s))
      (adjusted k p m t (grouped 8 false s)) 1 := by
  have u := grouped_higher k p.val m s
  unfold adjusted
  dsimp only
  split
  · rename_i a
    have age : ageAt 8 s = 1 := by
      have z := a.1
      rw [family_group] at z
      split_ifs at z <;> first | exact z | contradiction
    refine ⟨?_,u.live,u.idle,u.get⟩
    rw [zero_selection k age (h age) a.2]
    simp
  exact u

def adjustedCost (C : Multiset Group) := effectiveLine p m (C.map (adjusted k p m t))

theorem compare_group {n : ℕ} {g : Fin n → Status} {w : Window} (h : FullTag 8 g w) :
    effectiveQuote k p m familyCode g ≤
      adjustedCost k p m w.tx (groups (grouped 8 false) g) := by
  have c := compareFold (univ : Finset (Fin n))
    (fun i => ceilingRates k p.val 36 m familyCode (familyCode (g i)))
    (fun i => adjusted k p m w.tx (grouped 8 false (g i))) (fun _ => 1)
    (fun _ => ratePos ..) (fun _ => adjusted_nn ..) (fun _ => by norm_num)
    (fun i => compare_one k p m w.tx (g i) (h i))
    (effectiveCoeff p m) (effectiveNN p m) m 0 0
  simp only [prod_const_one,one_mul] at c
  rw [effectiveQuote,adjustedCost,groups,groups,Multiset.map_map,Multiset.map_map]
  exact c

#print axioms compare_group
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
