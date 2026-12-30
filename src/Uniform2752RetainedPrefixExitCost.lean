import Uniform2752RetainedPrefixLeg

/-! Sum the active ordinary exits without counting the near-marker
decline as a block exit. The latter has its own one-bit request. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type} [Fintype X] (p : X → Interval) (out : X → Prop)
  (x : X) (guard : Bool)

def activeSources : Finset X :=
  univ.filter fun y => out y ∧ Local.activeExit (p x).start ((p y).finish-1) guard

def exitCost (y : X) : ℚ :=
  if y ∈ activeSources p out x guard then increment (p y) (p x) else 0

theorem exitCost_nn (y : X) : 0 ≤ exitCost p out x guard y := by
  unfold exitCost
  split
  · exact Local.delta_nn _ _ _
  exact le_rfl

theorem exitCost_le (u e : ℕ)
    (stop : (p x).start ≤ 45) (hg : guard = true → (p x).start = 44)
    (pos : ∀ y, out y → 0 < (p y).finish)
    (limit : ∀ b ≤ 8, (univ.filter fun y => out y ∧ ((p y).finish-1)/4 = b).card ≤
      e + if u = 16 ∧ b = 0 then 2 else 0) :
    ∑ y, exitCost p out x guard y ≤ (Local.exitPrice u e (p x).start guard : ℚ) := by
  let E := activeSources p out x guard
  let turn := fun y => (p y).finish-1
  let origin := fun y => (p y).dst * 2^((p x).start-(p y).finish)
  have info (y) (hy : y ∈ E) : out y ∧ Local.activeExit (p x).start (turn y) guard :=
    (mem_filter.mp hy).2
  have size (b) (hb : b ≤ 8) (same : ∀ y ∈ E, turn y / 4 = b) :
      E.card ≤ e + if u = 16 ∧ b = 0 then 2 else 0 :=
    le_trans (card_le_card fun y hy =>
      mem_filter.mpr ⟨mem_univ _,(info y hy).1,same y hy⟩) (limit b hb)
  have sum := Local.exit_sum (z := (p x).src) stop hg E turn origin
    (fun y hy => (info y hy).2) size
  unfold exitCost
  rw [← sum_filter]
  have eq : (univ.filter fun y => y ∈ E) = E := by ext;simp
  change (∑ y ∈ univ.filter (fun y => y ∈ E), increment (p y) (p x)) ≤ _
  rw [eq]
  refine le_trans (sum_le_sum ?_) sum
  intro y hy
  rw [show turn y + 1 = (p y).finish from Nat.sub_add_cancel (pos y (info y hy).1)]
  exact le_rfl

#print axioms exitCost_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
