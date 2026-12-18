import Alias29BroadTerminal
import Alias29ContactsBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
def precise (u q b : ℕ) (s : Count) (i : ℕ) :=
  dyad (Radix.unpack Integer.B (Integer.phase u q (11-b) s.loc) i)
def envelope (u q b : ℕ) (s : Count) :=
  (2:ℚ)^reservePower s * dyad (Integer.uniform u q (11-b) s.k)
def eligible (b : ℕ) (s : Count) :=
  s.k+s.x+s.y+s.z < 11 ∧ (b=0 → s.x=0) ∧ (b≤1 → s.y=0) ∧ (b≤2 → s.z=0) ∧
  (b<9 → s.tx=0) ∧ (b<10 → s.ty=0) ∧ (b<11 → s.tz=0)
instance (b : ℕ) (s : Count) : Decidable (eligible b s) := by unfold eligible;infer_instance
def price (u q b : ℕ) (s : Count) (i : ℕ) :=
  if b=11 then max 0 (endPrice q unitScale s i / unitScale) else
  if eligible b s then min (precise u q b s i) (envelope u q b s)
  else envelope u q b s
def candidatePlan : Plan := fun k i => price (Event.width k) (i.val+1)
theorem posPrecise (u q b : ℕ) (s : Count) (i : ℕ) : 0 ≤ precise u q b s i := by
  unfold precise dyad; positivity
theorem posEnvelope (u q b : ℕ) (s : Count) : 0 ≤ envelope u q b s := by
  unfold envelope dyad; positivity
theorem posPrice (u q b : ℕ) (s : Count) (i : ℕ) : 0 ≤ price u q b s i := by
  unfold price
  split
  · exact le_max_left _ _
  split
  · exact le_min (posPrecise ..) (posEnvelope ..)
  exact posEnvelope ..
theorem underEnvelope (u q b : ℕ) (s : Count) (i : ℕ)
    (hz : s.tz ≤ s.z) (hk : s.k+s.z ≤ q) : price u q b s i ≤ envelope u q b s := by
  unfold price
  split
  · subst b
    apply max_le (posEnvelope ..)
    rw [div_le_iff₀ scalePos,mul_comm]
    exact broadTerminal u q s hz (by unfold pastCount;omega) i
  split
  · exact min_le_right _ _
  exact le_rfl
theorem underPrecise (u q b : ℕ) (s : Count) (i : ℕ)
    (hs : s.fits) (hz : s.tz ≤ s.z) (hl : eligible b s) (hi : i ≤ 65) :
    price u q b s i ≤ precise u q b s i := by
  unfold price
  split
  · subst b
    apply max_le (posPrecise ..)
    rw [div_le_iff₀ scalePos,mul_comm]
    exact stopValue q s hs hz i hi
  exact min_le_left _ _
theorem planFromSteps
    (h : ∀ k i b, b < 11 → Step (Fin (i.val+1)) (Event.width k) b
      (candidatePlan k i b) (candidatePlan k i (b+1))) : Certified candidatePlan where
  nz := fun _ _ _ _ _ _ => posPrice ..
  step := h
  last := by
    intro k i z j _
    unfold candidatePlan price
    rw [if_pos rfl]
    exact le_max_right _ _
#print axioms planFromSteps
#print axioms underPrecise
#print axioms underEnvelope
end
end Short2755.Primary.RootGame.Alias29.Reentry
