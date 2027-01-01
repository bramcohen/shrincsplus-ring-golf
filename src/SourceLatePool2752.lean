import SourceLateEntries2752

/-! SourceLean2752.md, Pool ordinary walks before stage five. -/
namespace RetainPacked2752.Late
open RetainBatch2752 WideRow Content
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable (q : Nat) (w : Fin 3 → Nat) (s : Fin 3 → Config)

def pooled : Nat → Batch Output
  | 0 => unionThree w (fun i => jointRun (s i) 5)
  | n+1 => advanceAll (5+n) q w s (pooled n)

theorem pooled_eq (hu : ∀ i, (s i).u ≤ 64) (hs : ∀ i, (s i).q = q) (hq : q ≤ 28)
    (n : Nat) (hn : n ≤ 2) (F : Price) :
    value (priceAt F) (pooled q w s n) =
    w 0 * value (priceAt F) (jointRun (s 0) (5+n)) +
    w 1 * value (priceAt F) (jointRun (s 1) (5+n)) +
    w 2 * value (priceAt F) (jointRun (s 2) (5+n)) := by
  induction n generalizing F with
  | zero => exact unionThree_eq w (fun i => jointRun (s i) 5) F
  | succ n ih =>
    have hb : 5+n ≤ 7 := by omega
    have h : 5 ≤ 5+n := by omega
    let G : Price := fun i _ x => ordinaryPrice 16 (5+n) q F (i,x)
    have eg : priceAt G = ordinaryPrice 16 (5+n) q F := rfl
    have step := ih (by omega) G
    rw [eg] at step
    rw [pooled, advanceAll_eq _ _ _ _ _ _ hb hq, step, (show 5+Nat.succ n = (5+n)+1 by rfl),
      stage_eq _ _ _ _ h hb hq (hu 0) (hs 0),
      stage_eq _ _ _ _ h hb hq (hu 1) (hs 1),
      stage_eq _ _ _ _ h hb hq (hu 2) (hs 2)]
    simp only [Nat.mul_add]
    ac_rfl

theorem seven_eq (hu : ∀ i, (s i).u ≤ 64) (hs : ∀ i, (s i).q = q) (hq : q ≤ 28)
    (F : Price) :
    value (priceAt F) (pooled q w s 2) =
    value (priceAt F) (unionThree w (fun i => jointRun (s i) 7)) := by
  rw [unionThree_eq]
  exact pooled_eq q w s hu hs hq 2 (by decide) F

#print axioms pooled_eq
#print axioms seven_eq
end RetainPacked2752.Late
