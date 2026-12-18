import Uniform2754ChainWarmProofTraceLagHornerPanelBridge
import Uniform2754ChainWarmProofTraceLagHornerThermalAccess
import Uniform2754ChainWarmProofTraceFallback
import Uniform2754ChainWarmProofTraceLagHornerDebtLate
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
open Send.Sleep.PackedRates (code combine extract ready exactRounded)
open Fallback (peakEq)

def leftBill (q : ℕ) (W : ℕ → ℕ) (m k j : ℕ) :=
  Tight.loop (fun l => if l ≤ k ∧ k-l < 26 then
    W l * payout (q-l) 2 (k-l) *
      Fallback.peakN (fun t => Lag.price WarmCore.Cube16B7.data m k (k-l) t j) (k-l+1)
    else 0) (q+1)

theorem leftDebt (q : ℕ) (W : ℕ → ℕ) (m : Mask) (k j : ℕ) :
    firstDebt q W m k j = leftBill q W (maskSlot m).val k j := by
  simp only [firstDebt,leftBill,Tight.loopEq,frontMax,peakEq]
  apply sum_congr rfl
  intro l _
  split
  · rw [show l+(k-l)=k by omega]
    rfl
  rfl

theorem leftFlat (q : ℕ) (W : Occupancy) (a : Item) (j : ℕ) :
    flatPrice q a.1.1 (sectionPrice a (j,0,0)) W =
      leftBill q (fun l => held q l W) (maskSlot a.1.2.2.1).val a.1.1 j := by
  simp only [flatPrice,leftBill,Tight.loopEq,Lag.Horner.Choice.Pool.spread,
    Lag.Horner.Choice.Pool.best,Lag.Horner.Choice.Pool.payoutEq,peakEq,sectionPrice]
  apply sum_congr rfl
  intro l _
  split
  · rw [←mul_assoc]
    rfl
  simp

def rightBill (j b c v : ℕ) :=
  Fallback.peakN (fun t => WarmCore.amount (WarmCore.Cube16B8.data (j+b) b t)
    (v*(j+b+1)+c)) (b+1)

theorem rightDebt (v : Mask) (j b c : ℕ) :
    backMax v j b c = rightBill j b c (maskSlot v).val := by
  rw [rightBill,peakEq]
  rfl

def hotRead (q s p y c : ℕ) :=
  extract (hotVector q s p c) y * 2048^(q-(q-(c+s+p)))

theorem hotReadEq {q s p y c : ℕ} (hq : q ≤ 28) (hc : c < 7)
    (hs : s+p ≤ q) (hy : y ≤ s+p) :
    hot q (s,p,y) c = hotRead q s p y c := by
  unfold hot hotRead hotVector
  dsimp only
  rw [exactRounded _ _ _ _ _ _ (by omega) (PackedRates.ready c hc).1,(PackedRates.ready c hc).2]
  simp

#print axioms leftDebt
#print axioms leftFlat
#print axioms rightDebt
#print axioms hotReadEq
def debtRead (q v k j b s p y : ℕ) :=
  (k-j).descFactorial s * payout (q-(k+b)) 3 p *
    Tight.loop (fun c => rightBill j b c v * hotRead q s p y (min 6 c)) (j+b+1)

theorem debtReadEq {q s p y : ℕ} (hq : q ≤ 28) (hs : s+p ≤ q) (hy : y ≤ s+p)
    (v : Mask) (k j b : ℕ) :
    debtWeight q v k j b (s,p,y) = debtRead q (maskSlot v).val k j b s p y := by
  simp only [debtWeight,debtRead,Tight.loopEq,rightDebt]
  congr 1
  apply sum_congr rfl
  intro c _
  rw [hotReadEq hq (by omega) hs hy]

def lateRead (q v k j b s p y : ℕ) :=
  payout (q-k) 2 b * Tight.loop (fun c =>
    Tight.loop (fun h => Lag.Horner.Panel.bill WarmCore.Cube16B8.data j b h v c) (b+1) *
      hotRead q s p y c) 7

theorem lateReadEq {q s p y : ℕ} (hq : q ≤ 28) (hs : s+p ≤ q) (hy : y ≤ s+p)
    (v m : Mask) (k j b l : ℕ) :
    hotWeight q ((k,l,m,v),s,p,y) j b = lateRead q (maskSlot v).val k j b s p y := by
  simp only [hotWeight,lateRead,Tight.loopEq]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [hotReadEq hq (mem_range.mp hc) hs hy]
  simp only [panelPay _ _ _ _ _ _ (mem_range.mp hc)]

#print axioms debtReadEq
#print axioms lateReadEq
def warmRead (q k j b s p y c l : ℕ) :=
  if k+b+p+l ≤ q then
    extract (warmVector q k j b s p c l) y * 2048^(min c (j+b)+s+p)
  else 0

theorem warmReadEq {q k j b s p y c : ℕ} (hq : q ≤ 28) (hc : c < 7)
    (hs : j+s ≤ k) (hy : y ≤ s+p) :
    signal q k j b (s,p,y) c = warmRead q k j b s p y c := by
  funext l
  unfold signal warmRead warmVector thermal
  dsimp only
  split
  · rw [exactRounded _ _ _ _ _ _ (by omega) (PackedRates.ready c hc).1,(PackedRates.ready c hc).2]
    congr 2
    omega
  rfl

def costRead (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k j b s p y c : ℕ) :=
  let P := fun flag => Lag.Horner.Panel.priceBand q cap k j b p m WarmCore.Cube16B7.data
    WarmCore.Cube16B8.data Z₁ Z₂ flag
  let g := warmRead q k j b s p y c
  Lag.Horner.Panel.readBand (P false) v c * Lag.Horner.anchor g (q-(k+b)) +
    Lag.Horner.Panel.readBand (P true) v c * Lag.Horner.rise g (q-(k+b))

theorem costReadEq {q cap k j b s p y c l : ℕ} (Z₁ Z₂ : Lag.Horner.Schedule) (m v : Mask)
    (hq : q ≤ 28) (hc : c < 7) (hs : j+s ≤ k) (hy : y ≤ s+p)
    (ok : packedSafe q cap Z₁ Z₂ ((k,l,m,v),s,p,y) j b) :
    packCost q cap Z₁ Z₂ ((k,l,m,v),s,p,y) j b c =
    costRead q cap Z₁ Z₂ (maskSlot m).val (maskSlot v).val k j b s p y c := by
  rw [packCostEq _ _ _ _ _ _ _ _ ok hc]
  dsimp only
  rw [warmReadEq hq hc hs hy]
  rfl

#print axioms costReadEq
