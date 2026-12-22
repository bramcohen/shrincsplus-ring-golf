import Uniform2754LightMenuFuel
import Uniform2754ChainWarmProofTraceLagHornerMenuBasket

/-! UNTESTED. Count occupied ladder levels without evaluating rule
codes or draw sets. The count is independent of the slot and load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

def depthCount (J : ℕ) (C : Finset Wide.Ticket) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, h => if h = 0 then 0 else depthCount J C n (belowHeight J C h) + 1

theorem ladder_length (q slot J : ℕ) (C : Finset Wide.Ticket) (n h : ℕ) :
    (ladder q slot J C n h).length = depthCount J C n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [ladder, depthCount]
    split
    · rfl
    · exact congrArg Nat.succ (ih _)

def levelsUsed (J : ℕ) (C : Finset Wide.Ticket) :=
  depthCount J C (Draws.ceiling J C) (Draws.ceiling J C)

theorem basket_depth (L B q slot J : ℕ) (C : Finset Wide.Ticket) (M : Finset Wide.Ticket → Op)
    (V : ℕ → ℕ → Ticket) (w : Stream) (F : Cost) (start : ℕ → ℕ)
    (hf : ∀ i b, fee L B (V i b) = F i b) (hw : ∀ n, w n B = start n)
    (k n : ℕ) (hn : levelsUsed J C + n < 521) :
    programWord (basket J C (PhysicalSum.ChainRim.rule q slot) M)
      (fun i => transfer L (V i)) w 521 (Draws.ceiling J C) k n B =
      basketValue q slot J C F start n k := by
  let h := Draws.ceiling J C
  let T := basket J C (PhysicalSum.ChainRim.rule q slot) M
  let l := ladder q slot J C h h
  have hl : shape T h l := ladderValid q slot J C M h h le_rfl
  have short : l.length+n < 521 := by
    rw [show l.length = levelsUsed J C from ladder_length q slot J C h h]
    exact hn
  have hs : ∀ a, T.quote 0 a = Move.draw := fun _ => rfl
  have hb : T.bands 0 = ∅ := by
    change Draws.live J C 0 = ∅
    ext i
    simp [Draws.live]
    omega
  rw [← tableEq]
  refine (table_stable L B V T w hs 521 (521+h) h k n l hl short (by omega)).trans ?_
  exact compiled F start hf hw hs hb h l hl (521+h) k n (by omega)

#print axioms basket_depth
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
