import Uniform2754ChainWarmProofTraceLagHornerAnyGeneratedTrial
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

namespace AnyLoad
namespace Large

namespace Generated
set_option maxHeartbeats 750000

/-- Each pair of degrees belongs to a single fee region. -/
def regionFor (a e : ℕ) : Region :=
  if 12 < a then .early else if 12 < e then .late else .short

theorem regionIff (a e : ℕ) (b : Region) :
    b.left a ∧ b.right e ↔ b = regionFor a e := by
  cases b <;> unfold regionFor <;> split_ifs <;>
    simp [Region.left,Region.right] <;> omega

def oneFee (M : Rates) (k n : ℕ) (m v : Mask) (s p y r a h : ℕ) :=
  let e := p-a+s+r
  let j := y-(h-r)
  let big := (regionFor a e).high
  if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
    (raiseTicket M.q a (M.early big (firstKey M.q big m) k a h) * h.choose r) *
      (raiseTicket M.q e (M.late big (rearKey M.q big v n s) s e j) * (e-s).descFactorial r)
  else 0

def perRegion (M : Rates) (k n : ℕ) (m v : Mask) (s p y r a h : ℕ) (b : Region) :=
  let e := p-a+s+r
  let j := y-(h-r)
  if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
    (raiseTicket M.q a (M.early b.high (M.earlySlot b.high m) k a h) * leftWeight b r a h) *
      (raiseTicket M.q e (M.late b.high (M.lateSlot b.high v n s) s e j) * rightWeight b s r e j)
  else 0

theorem perRegionSum (M : Rates) (k n : ℕ) (m v : Mask) (s p y r a h : ℕ) (hh : h ≤ a) :
    ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
      perRegion M k n m v s p y r a h b = oneFee M k n m v s p y r a h := by
  have mem : regionFor a (p-a+s+r) ∈ ([.short,.early,.late] : List Region).toFinset :=
    by cases regionFor a (p-a+s+r) <;> simp
  rw [sum_eq_single_of_mem _ mem]
  · have ok := (regionIff a (p-a+s+r) _).mpr rfl
    simp only [perRegion,oneFee]
    split
    · rw [leftWeight,rightWeight,if_pos ⟨ok.1,by omega⟩,if_pos ⟨ok.2,by omega⟩]
      simp only [Rates.earlySlot,Rates.lateSlot,firstKey,rearKey,lastKey,isolatedKey]
    rfl
  intro b _ hb
  have hno := mt (regionIff a (p-a+s+r) b).mp hb
  simp only [perRegion]
  split
  · by_cases f : b.left a
    · have g : ¬b.right (p-a+s+r) := fun h => hno ⟨f,h⟩
      simp [rightWeight,g]
    simp [leftWeight,f]
  rfl

def fastFee (M : Rates) (k n : ℕ) (m v : Mask) (s p y : ℕ) :=
  Tight.loop (fun r => Tight.loop (fun a => Tight.loop
    (fun h => oneFee M k n m v s p y r a h) (a+1)) (p+1)) (p+1)

theorem fastEq (M : Rates) (k n : ℕ) (m v : Mask) (s p y : ℕ) (hp : p ≤ M.q) :
    M.ceiling k n m v s p y = fastFee M k n m v s p y := by
  simp only [Rates.ceiling,sparseCell,fastFee,Tight.loopEq]
  rw [sum_comm]
  let G := oneFee M k n m v s p y
  trans ∑ r ∈ range (M.q+1), ∑ a ∈ range (M.q+1), ∑ h ∈ range (a+1), G r a h
  · apply sum_congr rfl
    intro r _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro h hh
    exact perRegionSum M k n m v s p y r a h (Nat.le_of_lt_succ (mem_range.mp hh))
  symm
  trans ∑ r ∈ range (p+1), ∑ a ∈ range (M.q+1), ∑ h ∈ range (a+1), G r a h
  · apply sum_congr rfl
    intro r _
    apply sum_subset (range_mono (by omega))
    intro a _ ha
    simp only [mem_range] at ha
    apply sum_eq_zero
    intro h _
    simp [oneFee,show ¬a ≤ p by omega]
  apply sum_subset (range_mono (by omega))
  intro r _ hr
  simp only [mem_range] at hr
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro h hh
  rw [mem_range] at hh
  unfold G oneFee
  dsimp only
  rw [if_neg (by omega)]

def derive (M : Rates) : Fee := fun m v k j b s p y =>
  let n := if v = 4 ∨ v = 8 then min 11 (Send.Sleep.capAt M.q (j+b)) else 0
  fastFee M k n (masked ⟨m%16,by omega⟩) (masked ⟨v%16,by omega⟩) s p y *
    p.factorial * 2048^(M.q-(s+p))

theorem derived (M : Rates) : M.contains (derive M) := by
  intro m v hm k j b s p y hj hb hl hp hy
  have ms : (⟨m.val%16,by omega⟩ : Fin 16) = m := Fin.ext (Nat.mod_eq_of_lt m.isLt)
  have vs : (⟨v.val%16,by omega⟩ : Fin 16) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have slot : ∀ i : Fin 16,(maskSlot (masked i)).val = i.val := by decide +kernel
  rw [fastEq M _ _ _ _ _ _ _ (by omega)]
  simp only [derive,ms,vs,lateClass,isolatedKey,slot,le_refl]

theorem deriveOk {q : ℕ} (hq : q ≤ 28) (d : Fin 4) :
    authorized q d (derive (computed q)) :=
  (computed q).permit (computedOk hq) d _ (derived _)
#print axioms deriveOk
