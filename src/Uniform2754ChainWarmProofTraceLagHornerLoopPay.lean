import Uniform2754ChainWarmProofTraceLagHornerLoopCash
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

def carriedRead (q cap : ℕ) (W : ℕ → ℕ) (Z : Lag.Horner.Schedule) (m k j : ℕ) :=
  if k ≤ cap then Lag.Horner.applyPrices q cap k 0 0 0
    (fun n t => Lag.price WarmCore.Cube16B7.data m k n t j) Z
  else leftBill q W m k j

theorem carriedReadEq (T : Frames i) (B : WidthBasis i) (cap : ℕ) (Z : Lag.Horner.Schedule)
    (a : Item) (j : ℕ) :
    hotPrice T B cap Z a j =
    carriedRead (i.val+1) cap (fun l => held (i.val+1) l (unified T B)) Z
      (maskSlot a.1.2.2.1).val a.1.1 j := by
  rw [hotPrice,carriedRead,leftFlat]
  rfl

def loadedRead (q cap : ℕ) (W : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (m v k j b s p y : ℕ) :=
  if k+b ≤ cap then
    if k+b+p ≤ q then
      (k-j).descFactorial s * Tight.loop (fun c => costRead q cap Z₁ Z₂ m v k j b s p y c) 7
    else 0
  else
    (k-j).descFactorial s * carriedRead q cap W Z₁ m k j *
      payout (q-k) 3 p * lateRead q v k j b s p y

theorem loadedReadEq (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (m v : Mask) (k j b s p y : ℕ)
    (hs : j+s ≤ k) (hy : y ≤ s+p) (hx : s+p ≤ i.val+1)
    (safe : k+b ≤ cap → k+b+p ≤ i.val+1 →
      packedSafe (i.val+1) cap Z₁ Z₂ (panelMask (i.val+1) m v k j b (s,p,y)) j b) :
    combinedPart T B cap Z₁ Z₂ (panelMask (i.val+1) m v k j b (s,p,y)) j b =
      loadedRead (i.val+1) cap (fun l => held (i.val+1) l (unified T B)) Z₁ Z₂
        (maskSlot m).val (maskSlot v).val k j b s p y := by
  unfold combinedPart loadedRead
  dsimp only
  rw [if_pos (show Send.Sleep.capAt (i.val+1) (j+b) =
    (panelMask (i.val+1) m v k j b (s,p,y)).1.2.1 from rfl)]
  by_cases h : k+b ≤ cap
  · rw [if_pos (show (panelMask (i.val+1) m v k j b (s,p,y)).1.1+b ≤ cap from h)]
    try rw [if_pos h]
    by_cases hp : k+b+p ≤ i.val+1
    · rw [if_pos (show (panelMask (i.val+1) m v k j b (s,p,y)).1.1+b+
        (panelMask (i.val+1) m v k j b (s,p,y)).2.2.1 ≤ i.val+1 from hp)]
      try rw [if_pos hp]
      rw [Tight.loopEq]
      apply congrArg (fun t => (k-j).descFactorial s*t)
      apply sum_congr rfl
      intro c hc
      exact costReadEq _ _ _ _ (by omega) (mem_range.mp hc) hs hy (safe h hp)
    rw [if_neg (show ¬(panelMask (i.val+1) m v k j b (s,p,y)).1.1+b+
        (panelMask (i.val+1) m v k j b (s,p,y)).2.2.1 ≤ i.val+1 from hp)]
    try rw [if_neg hp]
  rw [if_neg (show ¬(panelMask (i.val+1) m v k j b (s,p,y)).1.1+b ≤ cap from h)]
  try rw [if_neg h]
  unfold panelMask
  rw [carriedReadEq,lateReadEq (by omega) hx hy] <;> rfl

#print axioms loadedReadEq

def entireRead (q cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (m v k j b s p y : ℕ) :=
  loadedRead q cap W Z₁ Z₂ m v k j b s p y +
    if k+b+p ≤ q then leftBill q D m k j * payout (q-k) 2 b * debtRead q v k j b s p y
    else 0
