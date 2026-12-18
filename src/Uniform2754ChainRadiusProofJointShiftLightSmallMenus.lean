import Uniform2754ChainRadiusProofJointShiftLightSmallTotal
import Uniform2754ChainRadiusProofJointShiftLightHead
import Uniform2754ChainRadiusProofJointShiftLightPrune
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




open Paired.Duty.Numeric Paired.RapidRank

abbrev MenuRate := ℕ → ℕ → ℕ

structure SmallMenus (q : ℕ) (X Y : MenuRate) : Prop where
  low : 3 ≤ q
  high : q ≤ 5
  front : ∀ d : Fin 4, ∀ b m r, r ≤ q-b → emptyFront r q d b m 1
  live : ∀ d : Fin 4, ∀ w : Window, ∀ s m, m ∈ Bands.first d →
    s ≤ w.k → w.k+w.x ≤ q → w.k+2 ≤ q →
    cached gridUnit q d w s m 0 ≤ X w.k s
  due : ∀ d : Fin 4, ∀ w : Window, ∀ s m, d ∈ m →
    s+1 ≤ w.k → w.k+w.x ≤ q → w.k+2 ≤ q → 2 ≤ w.k →
    cached gridUnit q d w s m 1 ≤ Y w.k s

def collected (X Y : MenuRate) (k e l : ℕ) (off : Bool) :=
  let c := k+e+l
  sumTo (fun s =>
    livePrice k e l s * (if off then 0 else X c s) +
    dueSum k e l s * (if 2 ≤ e+l ∧ s+1 ≤ c then Y c s else 0)) (c+1)

theorem smallCollection {q : ℕ} {X Y : MenuRate} (ok : SmallMenus q X Y)
    (i : Fin 3) (d : Fin 4) (h j : Bool) (w : Window) (e l : ℕ)
    (good : w.k+w.x+e+l ≤ q) :
    contracted 5 gridUnit i q d h j w e l ≤
    if w.k+e+l+2 ≤ q then collected X Y w.k e l (h || j) else 0 := by
  have hq := ok.high
  let z := advance w e l
  have zk : z.k=w.k+e+l := rfl
  have zx : z.x=w.x := rfl
  let B := q-z.k
  let I := Paired.Duty.selected d h j
  let L := Partial.due h d
  have nonempty : ∀ m ∈ I,m.Nonempty := fun m hm => ⟨d,(mem_filter.mp (mem_filter.mp hm).1).2⟩
  unfold contracted
  dsimp only
  split
  · next hc =>
    unfold collected
    dsimp only
    rw [sumTo_eq]
    refine sum_le_sum fun s hs => ?_
    have hs' : s ≤ w.k+e+l := Nat.le_of_lt_succ (mem_range.mp hs)
    let G := fun m : Mask => cached gridUnit q d z s m (L m).card
    refine allMaskBound (Event.width i) w.k e l s q B _ _ I L G
      (by omega) hs' nonempty ?_ ?_ ?_
    · intro m hm em
      obtain ⟨a,b,c⟩ := firstOrDue d h j m hm em
      unfold G
      rw [em,card_empty,a,b]
      exact ok.live d z s m c (by omega) (by omega) (by omega)
    · intro m hm em elig
      unfold G
      unfold B at elig
      rw [em,if_pos (show 2 ≤ e+l ∧ s+1 ≤ w.k+e+l by omega)]
      exact ok.due d z s m (mem_filter.mp (mem_filter.mp hm).1).2 (by omega)
          (by omega) (by omega) (by omega)
    intro m hm em
    simp [weight,eligibleWeight,show e+l≤5 by omega,show ¬(L m).card*2≤e+l by omega]
  · next hc =>
    apply le_of_eq
    refine sum_eq_zero fun s hs => sum_eq_zero fun m hm => ?_
    unfold weight
    rw [if_pos (by omega)]
    unfold eligibleWeight
    dsimp only
    split
    · next hx =>
      have hi : (Partial.due h d m).card ≤ q-(q-z.k) := by unfold z advance;dsimp;omega
      have lo : q-z.k ≤ 1 := by omega
      rw [emptyCache gridUnit q d z s m _ 1 (ok.front d (q-z.k) m _ hi) lo,mul_zero]
    exact zero_mul _

#print axioms smallCollection

end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

