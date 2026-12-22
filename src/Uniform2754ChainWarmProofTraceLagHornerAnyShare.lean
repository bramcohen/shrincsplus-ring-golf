import Uniform2754ChainWarmProofTraceLagHornerAnyPrice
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

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General

/-- Two triples use the same owner and first group as mask 7. -/
def representative (m : Fin 16) : Fin 16 :=
  if m.val = 11 ∨ m.val = 13 then 7 else m

theorem keyEq (q : ℕ) (big : Bool) (m : Fin 16) :
    firstKey q big (masked (representative m)) = firstKey q big (masked m) := by
  have h : ∀ m : Fin 16, (masked (representative m)).card = (masked m).card ∧
      firstKey 0 false (masked (representative m)) = firstKey 0 false (masked m) := by decide +kernel
  by_cases hb : 13 ≤ q ∧ big
  · simp only [firstKey,if_pos hb,(h m).1]
  simpa only [firstKey,if_neg hb,show ¬(13 ≤ (0:ℕ) ∧ false = true) by simp, if_false] using (h m).2

/-- Whenever a short group has owner zero, the shift in both stamp demands vanishes. -/
theorem leftZero (q k a h : ℕ) (m : Fin 16) (hm : EightMenu.owner8 m = 0) :
    left q (EightMenu.owner8 m) k (masked m) false a h =
      left q (EightMenu.owner8 m) 0 (masked m) false a h := by
  rw [hm]
  unfold left
  apply congrArg (unpack q a 0 h)
  funext B n
  simp [PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General.combinedPrice]

theorem earlyZero (q k a h : ℕ) (m : Fin 16) (hm : EightMenu.owner8 m = 0) :
    (computed q).early false (firstKey q false (masked m)) k a h =
      (computed q).early false (firstKey q false (masked m)) 0 a h := by
  have all : ∀ m x : Fin 16,EightMenu.owner8 m = 0 →
      firstKey 0 false (masked x) = firstKey 0 false (masked m) → EightMenu.owner8 x = 0 := by
    decide +kernel
  change Finset.univ.sup (fun x : Fin 16 =>
      if firstKey q false (masked x) = firstKey q false (masked m) then
        left q (EightMenu.owner8 x) k (masked x) false a h else 0) =
    Finset.univ.sup (fun x : Fin 16 =>
      if firstKey q false (masked x) = firstKey q false (masked m) then
        left q (EightMenu.owner8 x) 0 (masked x) false a h else 0)
  apply congrArg (fun f : Fin 16 → ℕ => Finset.univ.sup f)
  funext x
  split
  · rename_i hx
    exact leftZero q k a h x (all m x hm (by simpa [firstKey] using hx))
  rfl

def countKey (m : Fin 16) (k s p : ℕ) :=
  if EightMenu.owner8 m = 0 ∧ s+p ≤ 12 then 0 else k

theorem oneShared (q k n : ℕ) (m : Fin 16) (v : Mask) (s p y r a h : ℕ) (hh : h ≤ a) :
    oneFee (computed q) k n (masked m) v s p y r a h =
      oneFee (computed q) (countKey m k s p) n (masked (representative m)) v s p y r a h := by
  simp only [oneFee,keyEq]
  split
  · rename_i hx
    unfold countKey
    split
    · rename_i hz
      have small : (regionFor a (p-a+s+r)).high = false := by
        rw [regionFor,if_neg (by omega),if_neg (by omega)]
        rfl
      rw [small]
      have he : (computed q).early false (firstKey (computed q).q false (masked m)) k a h =
          (computed q).early false (firstKey (computed q).q false (masked m)) 0 a h :=
        earlyZero q k a h m hz.1
      rw [he]
    rfl
  rfl

theorem feeShared (q k n : ℕ) (m : Fin 16) (v : Mask) (s p y : ℕ) :
    fastFee (computed q) k n (masked m) v s p y =
      fastFee (computed q) (countKey m k s p) n (masked (representative m)) v s p y := by
  simp only [fastFee,Tight.loopEq]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro h hh
  exact oneShared q k n m v s p y r a h (Nat.le_of_lt_succ (mem_range.mp hh))

def shared (q : ℕ) : Fee := fun m v k j b s p y =>
  let n := if v = 4 ∨ v = 8 then min 11 (Send.Sleep.capAt q (j+b)) else 0
  let x := (⟨m%16,by omega⟩ : Fin 16)
  fastFee (computed q) (countKey x k s p) n (masked (representative x))
    (masked ⟨v%16,by omega⟩) s p y * p.factorial * 2048^(q-(s+p))

theorem sharedEq (q : ℕ) : derive (computed q) = shared q := by
  funext m v k j b s p y
  simp only [derive,shared]
  rw [feeShared]
  rfl

theorem sharedOk {q : ℕ} (hq : q ≤ 28) (d : Fin 4) : authorized q d (shared q) :=
  sharedEq q ▸ deriveOk hq d
#print axioms sharedOk
