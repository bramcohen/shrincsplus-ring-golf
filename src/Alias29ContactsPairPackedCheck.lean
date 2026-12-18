import Alias29ContactsPairCompact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
structure Compact (u q s blast burst cut : ℕ) (B : Pricing) : Prop where
  flatB : ∀ b, b≤11 → flat (B b)
  guard : ∀ wide i j w, validState w q → active blast 11 wide w →
    totalInt w q i j * (s:ℤ) ≤ (B 11 wide i j w:ℤ)*totalDen q
  localRows : ∀ b, b<11 → ∀ i j w, validState w q → active blast b false w →
    fusedRow u b q (den u b) (capBase w u b q) (capCode w u b q) w i j
      (nextBill blast burst false (B (b+1))) cut ≤ B b false i j w * fusedDen b q (den u b)
  broadRows : ∀ b, b<11 → ∀ i j k, k≤q →
    fusedRow u b q 2048 (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j
      (nextBill blast burst true (B (b+1))) cut ≤ B b true i j (origin k) * fusedDen b q 2048

variable {u q s blast burst cut : ℕ} {B : Pricing}

theorem Compact.roll (h : Compact u q s blast burst cut B) (hu : Width u) :
    Roll u q s blast burst cut B := by
  refine ⟨h.guard,?_⟩
  intro b hb wide i j w v a
  cases wide
  · exact fusedLe u b q s _ _ _ w i j _ cut (validUnit hu hb).1 _ (h.localRows b hb i j w v a)
  apply le_trans (broadRow (h.flatB (b+1) hb) u b q s blast burst cut i j w)
  rw [bill,h.flatB b hb.le i j w]
  have k : w.k ≤ q := by have := v.2.2.2;omega
  exact fusedLe u b q s 2048 _ _ (origin w.k) i j _ cut (by decide) _
    (h.broadRows b hb i j w.k k)

theorem Compact.finish (k : Fin 3) (seen : Bool)
    (h : Compact (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := (h.roll (widthOK k)).check k seen p
#print axioms Compact.finish
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
