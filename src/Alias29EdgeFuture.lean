import Alias29GainZero
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
def slotWord (u q b : ℕ) (z : Count) (t i h : ℕ) :=
  Integer.phase u q (10-b) (z.next q t i h).loc
structure SlotBound (u q b : ℕ) (z : Count) (t i h : ℕ) : Prop where
  size : Integer.narrow (slotWord u q b z t i h)
  limit : ∀ r ≤ 65, price u q (b+1) (z.next q t i h) r ≤
    dyad (Radix.unpack Integer.B (slotWord u q b z t i h) r)
  same : b=10 → slotWord u q b z t i h = slotWord u q b z t i 0
theorem slotBound {u q b t i v : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hb : b<11) (h : soundCount q z) (e : eligible b z)
    (ht : t+z.x ≤ q) (hl : t+z.x+min z.y (q-t-z.x)<11) (hi : i ≤ t)
    (hv : v=0 ∨ (v=1 ∧ 8≤b ∧ i<t)) : SlotBound u q b z t i v := by
  obtain ⟨el,sc⟩ := nextEligible h e ht hl hi hv
  have fit := countFits sc hq
  have eq : 11-(b+1)=10-b := by omega
  constructor
  · unfold slotWord
    rw [←eq]
    exact nextWord hs (by omega) (by omega) sc el hq
  · intro r hr
    unfold slotWord
    rw [←eq]
    exact underPrecise _ _ _ _ _ fit sc.2.2.2.1 el hr
  · intro he
    have f0 := countFits (nextEligible h e ht hl hi (v:=0) (Or.inl rfl)).2 hq
    subst b
    change Integer.stopAt q (z.next q t i v).loc = Integer.stopAt q (z.next q t i 0).loc
    unfold Integer.stopAt
    rw [inspectLoc fit,inspectLoc f0]
    rfl
#print axioms slotBound
end
end Short2755.Primary.RootGame.Alias29.Reentry
