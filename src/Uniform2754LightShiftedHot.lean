import Uniform2754LightNearDifference

/-! UNTESTED. The hot maximum uses only flags with the last near
bit set. Its zero column needs no lane lookup. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def shiftedHot (q : ℕ) (d : Fin 4) (w : Window) (E L x y : ℕ) :=
  if x = 0 then 0 else
    (WideFinal.choices q d w E L WideFinal.near).sup fun f =>
      if f 1 then
        8 * laneWord (nearBase (upperProfile q d w E L (WideFinal.near f))) 1 (x-1) y
      else 0

theorem hotRows_shifted (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window) (E L x y : ℕ) :
    hotRows q d w E L x y = shiftedHot q d w E L x y := by
  have diff (f : Fin 2 → Bool) (hf : f ∈ WideFinal.choices q d w E L WideFinal.near) :
      let g := upperProfile q d w E L (WideFinal.near f)
      laneWord (hotGroups g) 1 x y - laneWord (quietGroups g) 1 x y =
        if x = 0 then 0 else if f 1 then 8 * laneWord (nearBase g) 1 (x-1) y else 0 := by
    let z := WideFinal.near f
    let g := upperProfile q d w E L z
    have hb := (mem_filter.mp hf).2
    have budget : (z 0).toNat + (z 1).toNat ≤ w.x := hb.1.1
    have hh := hb.1.2.2.2.1
    have hw : w.x ≤ 28 := by omega
    have sz : span (hotGroups g) ≤ 28 := by
      simp only [g, upperProfile, upperCold, span, hotGroups, hotCodes, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, groupOf, PhysicalSum.ChainRim.Duty.LatePair.decode]
      omega
    have last : g (8,0,8,1) = (f 1).toNat := rfl
    have one : g (8,0,8,1) ≤ 1 := by rw [last]; cases f 1 <;> decide
    refine (nearDifference_word g sz one x y).trans ?_
    rw [last]
    by_cases hx : x = 0
    · rw [if_pos hx, if_pos hx]
    rw [if_neg hx, if_neg hx]
    cases f 1
    · rw [if_neg (by decide : false ≠ true)]
      exact Nat.zero_mul _
    · rw [if_pos rfl]
      rfl
  unfold hotRows shiftedHot
  by_cases hx : x = 0
  · rw [if_pos hx]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun f hf => ?_)
    exact (diff f hf).le.trans (by simp [hx])
  · rw [if_neg hx]
    refine Finset.sup_congr rfl fun f hf => ?_
    exact (diff f hf).trans (if_neg hx)

#print axioms hotRows_shifted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
