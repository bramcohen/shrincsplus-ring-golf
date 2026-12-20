import Uniform2754HighSourceOrderedEventOrdTransferRepeat
import Uniform2754HighSourceOrderedEventOrdTransferPrune

/-! The path exception in the numerical model has no effect on the
price bound. Every repeated path request persists to the terminal cut. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass
attribute [local irreducible] reachable prefixMass
local instance : DecidableEq RequestRow := Classical.typeDecidableEq _

def liveAt (path : ℕ → Site) (t : ℕ) (x : RequestRow) := x.hidden (path t) ≤ 1

variable (path : ℕ → Site) (w : ℕ → Bool) (b : ℕ → ℚ) (E : ForestMass.Field)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "R" => fullRoots path w

include hp in
theorem path_sole (t : ℕ) (ht : t ≤ 44) : Sole R t (path t) (path (t+1)) := by
  intro j hj
  by_cases he : j = w t
  · rw [he,hp]
  have hn : j = (!w t) := by
    revert he
    cases j <;> cases w t <;> simp
  exfalso
  apply hj
  have hr : R (t+1) = {rt path w t} := if_pos ⟨by omega,by omega⟩
  rw [hr,hn]
  exact mem_singleton_self _

include hp in
theorem dead_edge (t : ℕ) (ht : t ≤ 44) (x y : RequestRow)
    (hx : ¬liveAt path t x) (hy : liveAt path (t+1) y) :
    exactEdge R b E t x y = 0 := by
  have hn : y ∉ routes R (twoDays t x y) t x := by
    intro hm
    unfold liveAt at hx hy
    have := repeated R _ t (path_sole path w hp t ht) (by omega : 2 ≤ x.hidden (path t))
      hm (day1 t x y)
    omega
  have hc : copies (routes R (twoDays t x y) t x) y = 0 := by
    unfold copies
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hm,he⟩ := List.mem_filter.mp hz
    exact hn ((of_decide_eq_true he) ▸ hm)
  rw [exactEdge,hc,Nat.cast_zero,mul_zero]

include hp in
theorem path_closed (hb : ∀ t, 0 ≤ b t) (he : ∀ t i, 0 ≤ E t i) :
    (exactChain R b E hb he).ClosedDiscard (liveAt path) 34 := by
  constructor
  · intro t _ ht x _ hx y _ hy
    exact dead_edge path w b E hp t (by omega) x y hx hy
  · intro x _ hx U
    change terminalCost R b E x U = 0
    unfold terminalCost closeAt
    split
    · rw [dead_edge path w b E hp 44 le_rfl x (pureWord U) hx (Nat.zero_le 1),zero_mul]
    · rfl

#print axioms path_closed
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
