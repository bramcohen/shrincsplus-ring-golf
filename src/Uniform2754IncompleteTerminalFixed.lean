import Uniform2754IncompleteTerminalTargetAverage
import Uniform2754IncompleteGuardFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Row Route)
open _root_.Uniform2754.IncompleteLaw (spec32)
variable {B : ℕ}

theorem orderedBound (A : Row t) (k : Fin 3) (branch : B = 36 ∨ B = 40)
    (route : Route.allowed t (.cut B)) (hi : n ≤ 28) (ratesOk : Rates A.roots)
    (price : Enough A.rho) : Ordered A k n B := by
  intro u ne s hs
  have size : u.card ≤ 28 := (show u.card ≤ n by simpa using card_le_univ u).trans hi
  have hr : u.Nonempty → 2 ≤ u.card ∧ u.card ≤ 28 := by
    intro h
    have := card_pos.mpr h
    omega
  have ha : t+22-B ≤ 8 := by have := route.2.2.1; omega
  have sub := containsMarks hs
  have h := targetAverage ratesOk ha price branch hi hr k sub
  simpa only [tailBill,endState,card_empty,inter_eq_right.mpr sub,factor] using h

theorem fixed36or40 (A : Row t) (k : Fin 3) (branch : B = 36 ∨ B = 40)
    (route : Route.allowed t (.cut B)) (hi : n ≤ 28) (checked : Differences A.roots)
    (ok : Matches spec32 lastCode) (price : Enough A.rho) : FixedSets A k n B :=
  fixedOfOrdered A k branch route hi checked ok
    (orderedBound A k branch route hi checked.rates price)

theorem fixedTerminal (A : Row t) (k : Fin 3) (branch : B = 36 ∨ B = 40 ∨ B = 44)
    (route : Route.allowed t (.cut B)) (ht : t ≤ 28) (hi : n ≤ 28)
    (checked : Differences A.roots) (ok : Matches spec32 lastCode)
    (price : Enough A.rho) : FixedSets A k n B := by
  by_cases endCut : B = 44
  · subst B
    exact GuardTile.fixed44 A k n ht checked.rates.guard
  exact fixed36or40 A k (by omega) route hi checked ok price

theorem roleTerminal (A : Row t) (k : Fin 3) (branch : B = 36 ∨ B = 40 ∨ B = 44)
    (route : Route.allowed t (.cut B)) (ht : t ≤ 28) (hi : n ≤ 28)
    (checked : Differences A.roots) (ok : Matches spec32 lastCode)
    (price : Enough A.rho) : RoleBound A k n B :=
  rolesFromSets A k B hi (fixedTerminal A k branch route ht hi checked ok price)

#print axioms orderedBound
#print axioms fixed36or40
#print axioms fixedTerminal
#print axioms roleTerminal
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
