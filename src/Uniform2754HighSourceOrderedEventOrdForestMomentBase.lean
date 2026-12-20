import Uniform2754HighSourceOrderedEventOrdForestMomentCombined

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

def basePrice (t : ℕ) : ℝ :=
  if ht : 10 ≤ t ∧ t ≤ 41 then kapF ⟨t-10,by omega⟩ else 1

theorem basePrice_eq (i : Fin 32) : basePrice (i.val+10) = (kapF i : ℝ) := by
  unfold basePrice
  rw [dif_pos (by omega)]
  rfl

def base : Schedule where
  lam := 6
  xi := 6
  kap := basePrice
  region := zone h path
  w := fun _ => 1438/100000
  B := fun t => 1+(rowB param t : ℝ)
  orph := absolute h path
  rootKid := fun t => kids (fullRoots path b (t-1))
  hlam := by norm_num
  hxi := by norm_num
  hkap := by
    intro t
    unfold basePrice
    split
    · exact zero_le_one.trans (by exact_mod_cast kapF_ge_one _)
    · exact zero_le_one
  hw := fun _ => by norm_num
  hB := fun t => add_nonneg zero_le_one (by exact_mod_cast (show 0 ≤ rowB param t from le_max_right _ _))
  horph := background_nonneg rateOK (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) 46

include hp in
theorem envelope_shift (i : Fin 31) (c : Coord) :
    env h i (c - cc (path (i.val+11))) =
      Date.Recur.envelope i h (2*center h path (i.val+10)-2) (center h path (i.val+11)) c := by
  let t := i.val+11
  have hroot : cc (rt path b (t-2)) = parentCC h t + (-2*zc (path (t-1))) -
      ((b (t-1)).toNat : Coord) := by
    have he := off_rt path b hp (t:=t-1) (by unfold t; omega)
    unfold off at he
    unfold cc parentCC
    rw [← he,show t-1-1 = t-2 by omega]
    ring
  have hs := step_zc (path (t-1)) (b (t-1))
  rw [← hp (t-1),Nat.sub_add_cancel (by unfold t; omega)] at hs
  have hr : 2*parentCC h t-2+34-(c-cc (path t)) =
      2*cc (rt path b (t-2))-2+34-c := by
    rw [hroot]
    unfold cc
    rw [hs]
    ring
  have hw : winCC h t+1031-(c-cc (path t)) = cc (rt path b (t-1))+1031-c := by
    unfold winCC
    rw [← off_rt path b hp (by unfold t; omega)]
    unfold off cc
    ring
  unfold env Date.Recur.envelope center
  dsimp only
  rw [hr,hw,show t-2 = i.val+10-1 by unfold t; omega]

#print axioms envelope_shift
#print axioms base
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
