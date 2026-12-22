import Uniform2754ChainOrderedProofNativeNineFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Finset Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- The nine earlier prices and the three prices using the shared rate cache
are disjoint. This statement works for both plain and thresholded sheets. -/
structure Joined (S : Fin 44 → ℕ → Sheet) where
  earlier : Fin 44 → PartialPage
  nine : ∀ u p, p ∈ activeDates → p.val%4≠3 → Checks (earlier p) (S p u)
  a : PartialPage
  b : PartialPage
  c : PartialPage
  checkA : ∀ u, Checks a (S 35 u)
  checkB : ∀ u, Checks b (S 39 u)
  checkC : ∀ u, Checks c (S 43 u)

namespace Joined
variable {S : Fin 44 → ℕ → Sheet} (Y : Joined S)
def terminals (p : Fin 44) : PartialPage :=
  if p.val=35 then Y.a else if p.val=39 then Y.b else if p.val=43 then Y.c else Y.earlier p

theorem terminalPrices (u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (Y.terminals p) (S p u) := by
  by_cases ha : p=35
  · subst p; exact Y.checkA u
  by_cases hb : p=39
  · subst p; exact Y.checkB u
  by_cases hc : p=43
  · subst p; exact Y.checkC u
  have va : p.val≠35 := fun h => ha (Fin.ext h)
  have vb : p.val≠39 := fun h => hb (Fin.ext h)
  have vc : p.val≠43 := fun h => hc (Fin.ext h)
  rw [terminals,if_neg va,if_neg vb,if_neg vc]
  refine Y.nine u p hp ?_
  rw [←twelveSet,List.mem_toFinset] at hp
  simp only [allTwelve,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide

theorem roundedPrices (n u : ℕ) (p : Fin 44) (hp : p ∈ activeDates) :
    Checks (allowRounded n (Y.terminals p)) (rounded n (Y.terminals p) (S p u)) :=
  allowRoundedOK n (Y.terminalPrices u p hp)
#print axioms roundedPrices
end Joined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
