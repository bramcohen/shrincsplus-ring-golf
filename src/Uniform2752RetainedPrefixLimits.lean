import Uniform2752RetainedPrefixPrice
import Uniform2752RetainedPrefixClass
import Uniform2752RetainedPrefixBetween
import Uniform2752RetainedPrefixIntervals

/-! For a position request, it suffices to check a potential edge
on pairs of requests of a single original record. The label pool
may contain choices from many different records. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype X] [DecidableEq X] {n q u : ℕ}
    (o : Fin u) (B : Finset (Fin q))
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (extra : X → X → ℚ)
    (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ extra x y)
    (order : Fin n → X) (D : Finset I)
    (stamp : X → ℕ) (time : ∀ t, stamp (order t) = t.val)
    (t : Fin n) (i : I)

local notation "A" => requests o B p pick base extra pos nn order
local notation "K" => order t

include time in
theorem position_limit (hq : 0 < q) (hz : (p K).src < 2049) (no : (p K).continued = false)
    (d : ℕ) (ex : (pool A D t i).card + d ≤ q)
    (credit : X → ℚ) (cn : ∀ y, 0 ≤ credit y)
    (inside : ∀ j ∈ D, pick K j ∈ B → ∃ r < t, pick (order r) j = pick K j)
    (pair : ∀ j ∈ D, ∀ r < t, pick (order r) j = pick K j →
      (∀ z, r < z → z < t → pick (order z) j ≠ pick K j) →
      increment (p (order r)) (p K) ≤ credit (order r) + extra K (order r) * scale (p K))
    (sum : (Local.basicPrice u q (p K).start - d + ∑ y, credit y) / scale (p K) ≤ base K) :
    ∑ l, residual o B p pick extra K (seen A D t.val i) l ≤ base K := by
  refine (position_sum o B p pick extra K _ credit hq hz no d ex cn ?_ ?_).trans sum
  · intro l hl y src
    obtain ⟨j,hj,eq,same⟩ := pool_witness A D t i l hl
    change pick K j = l at eq
    subst l
    rw [← same] at src
    obtain ⟨r,hr,hk,hit,gap⟩ := seen_source A D t.val j _ _ src
    subst y
    exact pair j hj r hr hit gap
  intro l hl src mem
  obtain ⟨j,hj,eq,same⟩ := pool_witness A D t i l hl
  change pick K j = l at eq
  subst l
  rw [← same] at src
  obtain ⟨r,hr,hit⟩ := inside j hj mem
  exact seen_unused A D t.val j _ src stamp time r hr hit

theorem continued_limit (hi : i ∈ D) (yes : (p K).continued = true)
    (fixed : ∀ j ∈ D, (∀ r < t, pick (order r) j = pick (order r) i) →
      pick K j = pick K i)
    (cost : 1 / 2^((p K).finish-(p K).start) ≤ base K) :
    ∑ l, residual o B p pick extra K (seen A D t.val i) l ≤ base K := by
  exact (continued_sum o B p pick extra K _ yes ⟨_,pool_fixed A D t i hi fixed⟩ (nn K)).trans cost

#print axioms position_limit
#print axioms continued_limit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
