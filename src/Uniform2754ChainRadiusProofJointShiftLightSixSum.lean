import Uniform2754ChainRadiusProofJointShiftLightSumMask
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




open Paired.Duty.Numeric

namespace SmallLane

abbrev Panel := ℕ → ℕ → MenuRate

structure Prices (q : ℕ) (P : Panel) : Prop where
  high : q ≤ 7
  front : ∀ d : Fin 4, ∀ b m r, r ≤ q-b → emptyFront r q d b m 1
  live : ∀ d : Fin 4, ∀ w : Window, ∀ s m, m ∈ Bands.first d →
    s ≤ w.k → w.k+w.x ≤ q → w.k+2 ≤ q →
    cached gridUnit q d w s m 0 ≤ P 0 (min m.card 2) w.k s
  due : ∀ d : Fin 4, ∀ w : Window, ∀ s m, d ∈ m → ∀ r, 1 ≤ r →
    s+r ≤ w.k → w.k+w.x ≤ q → w.k+2 ≤ q → 2*r ≤ w.k →
    cached gridUnit q d w s m r ≤ P r (min m.card 2) w.k s

theorem uniqueInvoice (i j : Bool) (F : Fin 4 → Mask → ℕ) (B : Mask → Mask → ℕ)
    (ok : ∀ d,∀ m ∈ Paired.Duty.selected d i j,F d m ≤ B m (Partial.due i d m)) :
    (∑ d,∑ m ∈ Paired.Duty.selected d i j,F d m) ≤ ∑ m,∑ t,B m t := by
  let S := fun d => Paired.Duty.selected d i j
  let U := fun m : Mask => univ.filter (fun d => m ∈ S d)
  have dist : (∑ d,∑ m ∈ S d,F d m) = ∑ m,∑ d ∈ U m, F d m := by
    have eq (d : Fin 4) : ∑ m ∈ S d,F d m = ∑ m, if m ∈ S d then F d m else 0 := by
      rw [←sum_filter,show univ.filter (fun m => m∈S d) = S d by ext m; simp]
    simp only [eq,U,sum_filter]
    rw [sum_comm]
  rw [dist]
  refine sum_le_sum fun m _ => ?_
  let L := fun d => Partial.due i d m
  refine le_trans (b:=∑ d ∈ U m,B m (L d))
    (sum_le_sum fun d hd => ok d m (mem_filter.mp hd).2) ?_
  have inj : Set.InjOn L ↑(U m) := by
    intro d hd e he
    exact distinctPrefixes i j m d e (mem_filter.mp hd).2 (mem_filter.mp he).2
  rw [← sum_image inj]
  exact sum_le_sum_of_subset (subset_univ _)

def account (P : Panel) (k e l s : ℕ) (off : Bool) (m t : Mask) :=
  let c := k+e+l
  let r := t.card
  if s+r ≤ c ∧ 2*r ≤ e+l ∧ ¬(r=0 ∧ off=true) then
    basisWeight 16 k (Paired.lanes e l) t m s * P r (min m.card 2) c s
  else 0

def collect (P : Panel) (k e l : ℕ) (off : Bool) :=
  sumTo (fun s => ∑ m,∑ t, account P k e l s off m t) (k+e+l+1)

theorem combined {q : ℕ} {P : Panel} (ok : Prices q P)
    (i : Fin 3) (h j : Bool) (w : Window) (e l : ℕ)
    (good : w.k+w.x+e+l ≤ q) :
    (∑ d,contracted 5 gridUnit i q d h j w e l) ≤
    if w.k+e+l+2 ≤ q then collect P w.k e l (h || j) else 0 := by
  have hq := ok.high
  let z := advance w e l
  have zk : z.k=w.k+e+l := rfl
  have zx : z.x=w.x := rfl
  split
  · next hc =>
    unfold contracted collect
    dsimp only
    rw [sum_comm,sumTo_eq]
    refine sum_le_sum fun s hs => uniqueInvoice h j _ _ ?_
    intro d m hm
    have hs' : s ≤ w.k+e+l := Nat.le_of_lt_succ (mem_range.mp hs)
    unfold weight
    rw [if_pos (show e+l ≤ 5 by omega)]
    unfold eligibleWeight account
    dsimp only
    split
    · next he =>
      have key : (advance w e l).k=w.k+e+l := rfl
      simp only [key] at he
      have no : ¬ ((Partial.due h d m).card=0 ∧ (h || j)=true) := by
        rintro ⟨em,v⟩
        obtain ⟨a,b,_⟩ := firstOrDue d h j m hm (card_eq_zero.mp em)
        simp [a,b] at v
      rw [if_pos (And.intro (by omega) (And.intro (by omega) no))]
      apply Nat.mul_le_mul_left
      by_cases empty : Partial.due h d m = ∅
      · obtain ⟨_,_,c⟩ := firstOrDue d h j m hm empty
        rw [empty,card_empty]
        exact ok.live d z s m c (by omega) (by omega) (by omega)
      exact ok.due d z s m (mem_filter.mp (mem_filter.mp hm).1).2 _
        (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)) (by omega) (by omega) (by omega) (by omega)
    rw [zero_mul];exact Nat.zero_le _
  · next hc =>
    refine le_of_eq (sum_eq_zero fun d _ => ?_)
    unfold contracted
    dsimp only
    refine sum_eq_zero fun s _ => sum_eq_zero fun m _ => ?_
    have hi : (Partial.due h d m).card ≤ 4 := by simpa using card_le_univ (Partial.due h d m)
    by_cases hx : (Partial.due h d m).card ≤ q-(q-z.k)
    · rw [emptyCache gridUnit q d z s m _ 1 (ok.front d (q-z.k) m _ hx) (by omega),mul_zero]
    have bad : ¬ (Partial.due h d m).card*2 ≤ e+l := by omega
    simp [weight,eligibleWeight,bad]

#print axioms combined
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
